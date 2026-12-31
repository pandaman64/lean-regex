import Regex
import Regex.Syntax.Parser
import RegexCorrectnessVibe.Backtracking.Search
import RegexCorrectnessVibe.ExprTree
import RegexCorrectnessVibe.Search
import Lean

open Regex.Data
open Regex.NFA.Semantics.Backtracking

example {re : Regex} (isr : re.IsSearchRegex) {s : String} (n : Nat) (p : s.Pos) :
    re.captureNextBuf n p = (Expr.Ordered.firstAtOrAfter isr.expr p).map
      (fun (_, _, writes) => Regex.Strategy.slotsBuffer n (historySlots writes)) :=
  isr.captureNextBuf_eq_ordered n p

example {re : Regex} (isr : re.IsSearchRegex) (s : String) :
    re.capture s = (Expr.Ordered.firstAtOrAfter isr.expr s.startPos).map
      (fun (_, _, writes) => ⟨(Regex.Strategy.slotsBuffer (re.maxTag + 1)
        (historySlots writes)).toArray⟩) :=
  isr.capture_eq_ordered s

example {re : Regex} (isr : re.IsSearchRegex) (s : String) :
    re.findAll s = ((Expr.Ordered.all isr.expr s.startPosPlusOne).map
      Expr.Ordered.SearchHit.toSlice).toArray :=
  isr.findAll_eq_ordered s

/-- Inspect proof bodies as well as types. The positive control below checks that
the walk can see across module boundaries. -/
private partial def pathDependency (env : Lean.Environment) (root : Lean.Name) :
    Except String (Option (List Lean.Name)) := do
  visit [(root, [])] {}
where
  visit (todo : List (Lean.Name × List Lean.Name)) (seen : Lean.NameSet) := do
    match todo with
    | [] => return none
    | (name, parents) :: rest =>
      if seen.contains name then
        visit rest seen
      else if (`Regex.NFA.Path).isPrefixOf name then
        return some (name :: parents).reverse
      else
        let some info := env.find? name | throw s!"Missing declaration {name}"
        let deps := info.getUsedConstantsAsSet.toList.map (fun dep => (dep, name :: parents))
        visit (deps ++ rest) (seen.insert name)

run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let check := fun name => Lean.ofExcept (pathDependency env name)
  -- This is the production-package legacy theorem, not its Ordered replacement.
  unless (← check `Regex.IsSearchRegex.captureNextBuf_soundness').isSome do
    throwError "dependency check could not see the legacy soundness proof's use of NFA.Path"
  for name in [`Regex.Data.Expr.Ordered.exists_leaf_iff_captures,
      `Regex.Data.Expr.Ordered.materialized_captures_of_mem_leaves,
      `Regex.Data.Expr.Ordered.tree_compile_eq,
      `Regex.Data.Expr.Ordered.firstAtOrAfter_some_iff,
      `Regex.Data.Expr.Ordered.firstAtOrAfter_none_iff,
      `Regex.IsSearchRegex.tree_firstAtOrAfter_eq_of_findStart,
      `Regex.IsSearchRegex.captureNextBuf_eq_firstAtOrAfter,
      `Regex.IsSearchRegex.captureNextBuf_eq_ordered,
      `Regex.IsSearchRegex.get_zero_of_firstAtOrAfter,
      `Regex.IsSearchRegex.capture_eq_firstAtOrAfter,
      `Regex.IsSearchRegex.capture_eq_ordered,
      `Regex.IsSearchRegex.searchNext_eq_ordered,
      `Regex.IsSearchRegex.matches_next_eq_ordered,
      `Regex.IsSearchRegex.captures_next_eq_ordered,
      `Regex.IsSearchRegex.find_eq_ordered,
      `Regex.IsSearchRegex.findAll_eq_ordered,
      `Regex.IsSearchRegex.captureAll_eq_ordered] do
    if let some chain ← check name then
      throwError "unexpected NFA.Path dependency: {chain}"

open Lean in
run_cmd Elab.Command.liftTermElabM do
  let env := (← getEnv).setExporting false
  for suffix in ["captureNextBuf_soundness'", "captureNextBuf_soundness",
      "captureNextBuf_completeness'", "captureNextBuf_completeness", "searchNext_some"] do
    let old ← getConstInfo (Name.str `Regex.IsSearchRegex suffix)
    let current ← getConstInfo (Name.str `Regex.IsSearchRegex.Ordered suffix)
    unless ← Meta.isDefEq old.type current.type do
      throwError "signature mismatch: {current.name}"
    if let some chain ← Lean.ofExcept (pathDependency env current.name) then
      throwError "unexpected NFA.Path dependency: {chain}"

/-- info: 'Regex.Data.Expr.Ordered.tree_compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Data.Expr.Ordered.tree_compile_eq

/-- info: 'Regex.Data.Expr.Ordered.firstAtOrAfter_compile_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Data.Expr.Ordered.firstAtOrAfter_compile_eq

/-- info: 'Regex.Data.Expr.Ordered.materialized_captures_of_mem_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Data.Expr.Ordered.materialized_captures_of_mem_leaves

/-- info: 'Regex.Data.Expr.Ordered.exists_leaf_iff_captures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Data.Expr.Ordered.exists_leaf_iff_captures

/-- info: 'Regex.IsSearchRegex.tree_firstAtOrAfter_eq_of_findStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.IsSearchRegex.tree_firstAtOrAfter_eq_of_findStart

private def exprLeaves (e : Expr) (s : String) : List (Nat × List (Nat × Nat)) :=
  (Expr.Ordered.tree e s.startPos).leaves.map fun (q, writes) =>
    (q.offset.byteIdx, writes.map fun (slot, p) => (slot, p.offset.byteIdx))

#eval show IO Unit from do
  let e := Expr.loop false true (.group 1 .epsilon)
  let s := ""
  let expected := [(0, [(2, 0), (3, 0)]), (0, [])]
  unless exprLeaves e s == expected do
    throw (IO.userError "greedy nullable star must try the empty capture before skipping")
  unless exprLeaves (.loop false false (.group 1 .epsilon)) s == expected.reverse do
    throw (IO.userError "lazy nullable star must try skipping before the empty capture")
  unless exprLeaves (.alternate .epsilon .epsilon) s == [(0, []), (0, [])] do
    throw (IO.userError "identical successes on sibling branches remain two leaves")
  unless exprLeaves (.group 1 (.concat (.char 'a') (.group 1 .epsilon))) "a" ==
      [(1, [(2, 0), (2, 1), (3, 1), (3, 1)])] do
    throw (IO.userError "a nested occurrence of the same tag must preserve every write in order")

private abbrev Observation := Nat × List (Option Nat)

private def observe {s : String} (n : Nat) (r : s.Pos × Slots s) : Observation :=
  (r.1.offset.byteIdx, (List.range n).map fun i => (r.2 i).map (·.offset.byteIdx))

private inductive ObservedTree where
  | fail
  | done (result : Observation)
  | fork (left right : ObservedTree)
  deriving BEq, Repr

private def observeTree {α : Type} (leaf : α → Observation) : Tree α → ObservedTree
  | .fail => .fail
  | .done r => .done (leaf r)
  | .fork l r => .fork (observeTree leaf l) (observeTree leaf r)

#eval show IO Unit from do
  -- On empty input, the body enters once. Trying it again revisits the open
  -- action, so the repeat fork must retain its failing left child.
  let e := Expr.loop false true (.group 1 .epsilon)
  let p := "".startPos
  let expected := ObservedTree.fork
    (.fork .fail (.done (0, [none, none, some 0, some 0])))
    (.done (0, [none, none, none, none]))
  let expr := observeTree (fun (q, writes) => observe 4 (q, historySlots writes)) (Expr.Ordered.tree e p)
  let nfa := observeTree (observe 4) (tree e p)
  unless expr == expected && nfa == expected do
    throw (IO.userError s!"nullable star tree shape: expected {repr expected}; Expr {repr expr}; NFA {repr nfa}")

#eval show IO Unit from do
  -- Distinct sibling cursors share one group close. Neither equal alternatives
  -- nor repeated slot writes may be collapsed to a single observation.
  let e := Expr.group 1 (.alternate (.group 1 .epsilon) (.group 1 .epsilon))
  let p := "".startPos
  let leaves := (Expr.Ordered.tree e p).leaves.map fun (_, writes) => writes.map Prod.fst
  unless leaves == [[2, 2, 3, 3], [2, 2, 3, 3]] do
    throw (IO.userError s!"identical alternatives lost leaves or raw writes: {repr leaves}")

private def starts (s : String) (p : s.Pos) : List s.Pos :=
  p :: if h : p = s.endPos then [] else starts s (p.next h)
termination_by p

private def compareAt (e : Expr) {s : String} (p : s.Pos) : IO Unit := do
  let nfa := Regex.NFA.compile e
  let n := nfa.maxTag + 1
  let newTree := Expr.Ordered.tree e p
  let project := fun (r : Expr.Ordered.Result s) => observe n (r.1, historySlots r.2)
  let leaves := newTree.leaves
  unless leaves.all (fun (_, writes) => writes.all fun (slot, _) => slot < n) do
    throw (IO.userError s!"{repr e} wrote outside the production capture slots")
  let actual := leaves.map project
  let expected := (tree e p).leaves.map (observe n)
  unless newTree.first.map project == (firstAt nfa.nodes nfa.start p).map (observe n) &&
      actual == expected && observeTree project newTree == observeTree (observe n) (tree e p) do
    throw (IO.userError s!"{repr e} on {repr s} at {p.offset.byteIdx}: Expr {repr actual}; NFA {repr expected}")

#eval show IO Unit from do
  -- Guard only the loop split, and the first case can incorrectly consume a.
  let revisitChoice := Expr.loop true true (.alternate .epsilon (.char 'a'))
  -- Guard the loop split and the body entry, and the second case can still
  -- incorrectly consume b by revisiting the choice *inside* the body.
  let revisitInterior := Expr.loop false true
    (.concat (.alternate (.char 'a') .epsilon) (.alternate .epsilon (.char 'b')))
  for (e, hay, endpoint) in [(revisitChoice, "a", 0), (revisitInterior, "ab", 1)] do
    unless (Expr.Ordered.tree e hay.startPos).first.map (·.1.offset.byteIdx) == some endpoint do
      throw (IO.userError s!"unexpected first endpoint for {repr e} on {repr hay}")
    for p in starts hay hay.startPos do
      compareAt e p
  compareAt (.group 1 (.concat (.char 'a') (.group 1 .epsilon))) "a".startPos
  for (pattern, hay) in [
      ("()*", ""), ("()*?", ""), ("()+", ""), ("^(|a)*b$", "ab"),
      ("^(a|$)+$", "a"), ("^(a|$)(a|$)*$", "a"),
      ("(((b|(a*?)))+)*", "ba"), ("((|é)*)*b", "éb"), ("((a)|b)*", "ab"),
      ("[aé]+?b", "aéb"), ("ab|()", "ac"), ("(é|)\\b", "éa"), ("$", "猫")] do
    let .ok e := Regex.Syntax.Parser.parse pattern
      | throw (IO.userError s!"failed to parse {pattern}")
    for p in starts hay hay.startPos do
      compareAt e p

/-- Exprs of a given height, including repeated tags and every loop mode. -/
private def expressions : Nat → List Expr
  | 0 => [.empty, .epsilon, .anchor .eos, .anchor .wordBoundary, .char 'a', .char 'é']
  | n + 1 =>
    let smaller := expressions n
    let unary := smaller.flatMap fun e =>
      [.group 1 e, .loop false true e, .loop false false e, .loop true true e, .loop true false e]
    let binary := smaller.flatMap fun l =>
      (expressions 0).flatMap fun r => [.concat l r, .concat r l, .alternate l r, .alternate r l]
    unary ++ binary

#eval show IO Unit from do
  let mut count := 0
  for e in expressions 0 ++ expressions 1 ++ expressions 2 do
    for hay in ["", "a", "aa", "é", "aé", "éa", "aéa", "b"] do
      for p in starts hay hay.startPos do
        compareAt e p
        count := count + 1
  IO.println s!"{count} Expr/NFA anchored comparisons agree (complete tree, all slots)"

#eval show IO Unit from do
  -- The first failure is at byte zero; advancing must skip the whole character.
  let s := "éb"
  unless (Expr.Ordered.firstAtOrAfter (.char 'b') s.startPos).map
      (fun (p, q, _) => (p.offset.byteIdx, q.offset.byteIdx)) == some (2, 3) do
    throw (IO.userError "unanchored search did not advance across a UTF-8 character")
  for (pattern, hay, expected) in [
      ("(ab*c)|(b)", "abbc", some (0, 4)), ("(ab*c)|(b)", "abbx", some (1, 2)),
      ("$", "猫", some (3, 3)), ("(b)", "éb", some (2, 3)), ("b", "é", none)] do
    let .ok e := Regex.Syntax.Parser.parse pattern
      | throw (IO.userError s!"failed to parse {pattern}")
    let nfa := Regex.NFA.compile e
    let n := nfa.maxTag + 1
    let atStart := Expr.Ordered.firstAtOrAfter e hay.startPos
    unless atStart.map (fun (a, b, _) => (a.offset.byteIdx, b.offset.byteIdx)) == expected do
      throw (IO.userError s!"wrong unanchored result for {pattern} on {repr hay}")
    for p in starts hay hay.startPos do
      let actual := (Expr.Ordered.firstAtOrAfter e p).map fun (a, b, w) =>
        (a.offset.byteIdx, observe n (b, historySlots w))
      let reference := (firstAtOrAfter nfa.nodes nfa.start p).map fun (a, b, slots) =>
        (a.offset.byteIdx, observe n (b, slots))
      unless actual == reference do
        throw (IO.userError s!"unanchored Expr/NFA mismatch for {pattern} on {repr hay} at {p.offset.byteIdx}")

#eval show IO Unit from do
  let a := Expr.char 'a'
  let b := Expr.char 'b'
  let l := Expr.alternate a .epsilon
  let r := Expr.alternate .epsilon b
  let seeds := [l,r,.concat l r,.concat r l,.alternate l r,.group 1 l,.group 1 r,.epsilon,a]
  let mut count := 0
  for x in seeds do
    for y in seeds do
      for req in [false,true] do
        for g in [false,true] do
          let z := Expr.loop req g x
          for body in [Expr.concat z y, .concat y z, .alternate z y, .group 1 (.concat z y), .concat (.group 1 x) (.group 1 y), .loop false g (.concat x y)] do
            for hay in ["", "ab", "ba", "aaa", "abb", "éab"] do
              for p in starts hay hay.startPos do
                compareAt (.loop (!req) (!g) body) p
                count := count + 1
  IO.println s!"{count} nested exact trees agree with NFA"
