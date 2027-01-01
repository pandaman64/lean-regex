module

import all RegexCorrectness.Ordered.BoundedBacktracker.Projection
import all RegexCorrectness.Ordered.BoundedBacktracker.Reference
public import RegexCorrectness.Ordered.Backtracking.Search
public import RegexCorrectness.Ordered.BoundedBacktracker.Projection
import all Regex.Data.BVPos

open Regex.Data (BitMatrix BVPos)
open Regex.Backtracker
open Regex.NFA.Semantics.Backtracking
open String (Pos)

namespace Regex.Backtracker

private def observe {s : String} {nfa : NFA} {start : Pos s}
    (t : StackEntry (HistoryStrategy s) nfa start) : Pos s × Slots s :=
  Reference.result (projectEntry t)

private theorem initial_covered {s : String} {nfa : NFA} {start : Pos s} :
    Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (projectSeen (nfa := nfa) (startPos := start) (BitMatrix.zero _ _)) := by
  rw [projectSeen_zero]
  constructor <;> simp

/-- A single production DFS attempt has the reference endpoint and all reference slots.
The coverage premise permits both a fresh matrix and reuse after failed starts. -/
private theorem anchored {s : String} (nfa : NFA) (wf : nfa.WellFormed) {start : Pos s}
    (p : BVPos start) (visited : BitMatrix nfa.size (start.remainingBytes + 1))
    (covered : Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (projectSeen (nfa := nfa) visited)) :
    let res := captureNextAuxWithEnd (HistoryStrategy s) nfa wf start visited
      [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩]
    res.1.map observe = firstAt nfa.nodes nfa.start p.current ∧
      (res.1 = none → Priority.Covered Prod.fst (Reference.accept nfa.nodes)
        (Reference.children nfa.nodes) [] (projectSeen (nfa := nfa) res.2)) := by
  have run := captureNextAuxWithEnd_run nfa wf start visited
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩]
  dsimp only
  constructor
  · have eq := Reference.run_result_eq_firstAt run covered
    rw [Option.map_map] at eq
    exact eq
  · intro failed
    exact run.covered_of_failure (Reference.respectsKey _) (by rw [failed]; rfl) covered

/-- Observe just one start of the production traversal, without advancing on failure. -/
public def captureAnchoredSlots {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s) :
    Option (Pos s × Slots s) :=
  (captureNextAuxWithEnd (HistoryStrategy s) nfa wf p (BitMatrix.zero _ _)
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, BVPos.start p⟩]).1.map observe

/-- The bounded traversal agrees with ordered DFS at an exact start. -/
public theorem captureAnchoredSlots_eq_firstAt {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) : captureAnchoredSlots nfa wf p = firstAt nfa.nodes nfa.start p :=
  (anchored nfa wf (BVPos.start p) (BitMatrix.zero _ _) initial_covered).1

private theorem go_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed) {start : Pos s}
    (p : BVPos start) (visited : BitMatrix nfa.size (start.remainingBytes + 1))
    (covered : Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (projectSeen (nfa := nfa) visited)) :
    (captureNextWithEnd.go (HistoryStrategy s) nfa wf start p visited).map
        (fun (q, hist) => (q, historySlots hist)) =
      (firstAtOrAfter nfa.nodes nfa.start p.current).map Prod.snd := by
  have agree := anchored nfa wf p visited covered
  dsimp only at agree
  rw [captureNextWithEnd.go, firstAtOrAfter_eq]
  generalize h : captureNextAuxWithEnd (HistoryStrategy s) nfa wf start visited
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩] = res at agree ⊢
  obtain ⟨result, visited'⟩ := res
  rw [← agree.1]
  cases result with
  | some e => rfl
  | none =>
    by_cases hn : p ≠ s.endBVPos start
    · have hp := BVPos.ne_end_iff_current_ne_end.mp hn
      simp only [Option.map_none, dite_eq_left hn, dite_eq_right hp]
      exact go_eq_firstAtOrAfter nfa wf (p.next hn) visited' (agree.2 rfl)
    · have hp : p.current = s.endPos := by
        rw [ne_eq, Decidable.not_not] at hn
        rw [hn]
        rfl
      simp [hn, hp]
termination_by p

/-- Production bounded DFS chooses the same endpoint and capture slots as ordered backtracking. -/
public theorem captureNextWithEnd_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) :
    (captureNextWithEnd (HistoryStrategy s) nfa wf p).map (fun (q, h) => (q, historySlots h)) =
      (firstAtOrAfter nfa.nodes nfa.start p).map Prod.snd :=
  go_eq_firstAtOrAfter nfa wf (BVPos.start p) (BitMatrix.zero _ _) initial_covered

end Regex.Backtracker
