import Lean
import RegexCorrectness.Ordered.Search.Correctness
import RegexCorrectness.Ordered.Search.EngineCorrectness
import RegexCorrectness.Ordered.Search.Iterator

/-! Standalone test outside the module system so the private environment includes imported proof
bodies. Run `lake env lean -DwarningAsError=true RegexCorrectness/Tests/Dependencies.lean`
from `correctness` after building the imports. -/

open Lean Elab Command

namespace RegexCorrectness.Tests.Dependencies

private def formatPath (path : List Name) : String :=
  String.intercalate " → " (path.reverse.map Name.toString)

/-- Find one matching dependency. Visit the whole closure so that a missing declaration always
fails, even when a matching dependency has already been found. Paths are stored in reverse. -/
private partial def findDependency (env : Environment) (isTarget : Name → Bool)
    (pending : List (Name × List Name)) (seen : NameSet := {}) (found : Option (List Name) := none) :
    CommandElabM (Option (List Name)) := do
  match pending with
  | [] => return found
  | (name, parents) :: rest =>
    if seen.contains name then
      return ← findDependency env isTarget rest seen found
    let path := name :: parents
    let some info := env.find? name
      | throwError "missing declaration {name}: {formatPath path}"
    let found := if found.isNone && isTarget name then some path else found
    let pending := info.getUsedConstantsAsSet.foldl (fun todo dep => (dep, path) :: todo) rest
    findDependency env isTarget pending (seen.insert name) found

private def expectDependency (root target : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  unless (env.find? target).isSome do
    throwError "missing expected dependency declaration {target}"
  let some path ← findDependency env (· == target) [(root, [])]
    | throwError "expected a dependency from {root} to {target}, but found none"
  logInfo m!"expected dependency: {formatPath path}"

private def checkAxioms (root : Name) : CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- Use Lean's axiom collection separately; it also reads summaries for imported declarations.
  let unexpected := (← collectAxioms root).filter fun ax => !allowed.contains ax
  unless unexpected.isEmpty do
    throwError "unexpected axioms for {root}: {String.intercalate ", " (unexpected.toList.map Name.toString)}"

-- These names stay forbidden after the old declarations are removed.
private def pathNames : List Name :=
  [`Regex.NFA.Path, `Regex.NFA.captures_of_path_compile, `Regex.NFA.path_of_captures_compile]

/-- Reject old Path dependencies and unexpected axioms. -/
private def checkOrdered (roots : List Name) (forbidden : List Name := pathNames) :
    CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  for root in roots do
    if let some path ← findDependency env (fun name =>
        forbidden.any (·.isPrefixOf (privateToUserName name))) [(root, [])] then
      throwError "forbidden dependency: {formatPath path}"
    checkAxioms root
  logInfo m!"Checked {roots.length} declarations for Path dependencies and unexpected axioms"

-- Positive control: the traversal can see the body of an imported theorem, not just its type.
run_cmd
  expectDependency ``Regex.IsSearchRegex.captureNextBuf_soundness'
    ``Regex.Data.Expr.Ordered.searchBuffer_soundness

run_cmd
  checkOrdered
    [``Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter,
     ``Regex.VM.captureNextBuf_eq_firstAtOrAfter,
     ``Regex.Backtracker.captureNextBuf_eq_ordered,
     ``Regex.VM.captureNextBuf_eq_ordered,
     ``Regex.backtracker_eq_vm,
     ``Regex.Backtracker.captureNext_soundness,
     ``Regex.Backtracker.captureNext_completeness',
     ``Regex.Backtracker.captureNext_completeness,
     ``Regex.Backtracker.decideSearchProblem,
     ``Regex.VM.captureNext_soundness,
     ``Regex.VM.captureNext_completeness',
     ``Regex.VM.captureNext_completeness,
     ``Regex.VM.decideSearchProblem,
     ``Regex.IsSearchRegex.captureNextBuf_eq_firstAtOrAfter,
     ``Regex.IsSearchRegex.captureNextBuf_eq_ordered,
     ``Regex.IsSearchRegex.captureNextBuf_soundness',
     ``Regex.IsSearchRegex.captureNextBuf_soundness,
     ``Regex.IsSearchRegex.captureNextBuf_completeness,
     ``Regex.IsSearchRegex.captureNextBuf_completeness',
     ``Regex.IsSearchRegex.searchNext_some,
     ``Regex.IsSearchRegex.decideSearchProblem,
     ``Regex.IsSearchRegex.capture_eq_ordered,
     ``Regex.IsSearchRegex.searchNext_eq_ordered,
     ``Regex.IsSearchRegex.matches_next_eq_ordered,
     ``Regex.IsSearchRegex.captures_next_eq_ordered,
     ``Regex.IsSearchRegex.find_eq_ordered,
     ``Regex.IsSearchRegex.findAll_eq_ordered,
     ``Regex.IsSearchRegex.captureAll_eq_ordered]

/-- error: missing declaration Regex.MissingOrderedTest: Regex.MissingOrderedTest -/
#guard_msgs in
run_cmd checkOrdered [`Regex.MissingOrderedTest]

/-- error: forbidden dependency: Regex.IsSearchRegex.captureNextBuf_soundness' → Regex.Data.Expr.Ordered.searchBuffer_soundness -/
#guard_msgs in
run_cmd
  checkOrdered [``Regex.IsSearchRegex.captureNextBuf_soundness']
    [``Regex.Data.Expr.Ordered.searchBuffer_soundness]

/-- error: unexpected axioms for sorryAx: sorryAx -/
#guard_msgs in
run_cmd checkOrdered [``sorryAx]

end RegexCorrectness.Tests.Dependencies