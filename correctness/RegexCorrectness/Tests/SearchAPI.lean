import Lean
import RegexCorrectness.Backtracker.Correctness
import RegexCorrectness.VM.Correspondence.Correctness
import RegexCorrectness.Regex.Basic
import RegexCorrectness.Ordered.Search

open String (Pos)
open Regex (NFA BufferStrategy)
open Regex.Data (Expr)
open Regex.Strategy (EquivMaterializedUpdate materializeRegexGroups slotsBuffer)
open Regex.NFA.Semantics.Backtracking (historySlots)
open RegexCorrectness.Spec (SearchProblem)

section
variable {s : String} (e : Expr) (n : Nat) (p : Pos s)

example : Expr.Ordered.searchBuffer e n p =
    (Expr.Ordered.firstAtOrAfter e p).map (fun (_, _, writes) =>
      slotsBuffer n (historySlots writes)) := rfl

example : Expr.Ordered.searchBuffer e n p = none ↔ ¬ SearchProblem e p :=
  Expr.Ordered.searchBuffer_none_iff

example : Regex.Backtracker.captureNextBuf (NFA.compile e) NFA.compile_wf n p =
    Expr.Ordered.searchBuffer e n p := Regex.Backtracker.captureNextBuf_eq_ordered e n p

example : Regex.VM.captureNextBuf (NFA.compile e) NFA.compile_wf n p =
    Expr.Ordered.searchBuffer e n p := Regex.VM.captureNextBuf_eq_ordered e n p

example (nfa : NFA) (wf : nfa.WellFormed) :
    Regex.Backtracker.captureNextBuf nfa wf n p = Regex.VM.captureNextBuf nfa wf n p :=
  Regex.backtracker_eq_vm nfa wf n p

example {re : Regex} (isr : re.IsSearchRegex) {matched : Regex.Buffer s n}
    (hit : re.captureNextBuf n p = some matched) :
    ∃ a b groups, p ≤ a ∧ isr.expr.Captures a b groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      ∀ r q other, p ≤ r → isr.expr.Captures r q other → a ≤ r :=
  Regex.IsSearchRegex.captureNextBuf_soundness_leftmost (h := hit) (isr := isr)

example (disj : e.Disjoint) {matched : Regex.Buffer s n}
    (hit : Regex.Backtracker.captureNext (BufferStrategy s n) (NFA.compile e) NFA.compile_wf p =
      some matched) :
    ∃ a b groups, p ≤ a ∧ e.Captures a b groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched :=
  Regex.Backtracker.captureNext_soundness (disj := disj) (hresB := hit)

example (miss : Regex.VM.captureNext (BufferStrategy s n) (NFA.compile e) NFA.compile_wf p = none) :
    ¬ SearchProblem e p :=
  Regex.VM.captureNext_completeness (hresB := miss)

-- Exercise the legacy public buffer soundness call and its group-zero guarantee.
example {re : Regex} (isr : re.IsSearchRegex) {matched : Regex.Buffer s n}
    (hit : re.captureNextBuf n p = some matched) (hn : 2 ≤ n) :
    ∃ a b groups, p ≤ a ∧ isr.expr.Captures a b groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      matched[0] = .pos a ∧ matched[1] = .pos b :=
  Regex.IsSearchRegex.captureNextBuf_soundness (h := hit) isr (le := hn)

end

private def checkEngineDecisions (s : String) : Bool × Bool :=
  let e := Expr.char 'b'
  have disj : e.Disjoint := by simp [e, Expr.Disjoint]
  let p := s.startPos
  (@decide _ (Regex.Backtracker.decideSearchProblem (e := e) (pos := p) (disj := disj)),
    @decide _ (Regex.VM.decideSearchProblem (e := e) (pos := p) (disj := disj)))

#guard checkEngineDecisions "猫b" == (true, true)
#guard checkEngineDecisions "猫" == (false, false)

-- The preferred branch matches one byte and writes an empty group. The longer
-- branch loses, so its group's slots must stay unset even in a full buffer.
#eval show IO Unit from do
  let s := "猫bb"
  let e : Expr := .group 0 (.alternate
    (.concat (.group 1 .epsilon) (.char 'b'))
    (.group 2 (.concat (.char 'b') (.char 'b'))))
  let expected := [some 3, some 4, some 3, some 3, none, none]
  for n in [0, 1, 2, 3, 6] do
    let results := [Expr.Ordered.searchBuffer e n s.startPos,
      Regex.Backtracker.captureNextBuf (NFA.compile e) NFA.compile_wf n s.startPos,
      Regex.VM.captureNextBuf (NFA.compile e) NFA.compile_wf n s.startPos]
    for result in results do
      let actual := result.map fun buffer => buffer.toList.map fun slot =>
        if valid : slot.isValid then some (slot.asPos valid).offset.byteIdx else none
      unless actual == some (expected.take n) do
        throw (IO.userError s!"unexpected ordered slots at buffer length {n}: {actual}")