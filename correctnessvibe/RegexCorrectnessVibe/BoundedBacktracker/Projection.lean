module

import all Regex.Backtracker.Basic
import all Regex.Data.BitMatrix
import all Regex.Data.BVPos
import all RegexCorrectness.Backtracker.Basic
import RegexCorrectness.Data.BVPos
import RegexCorrectnessVibe.BoundedBacktracker.Reference
public import Regex.Backtracker.Basic
public import RegexCorrectnessVibe.Backtracking.Slots
public import RegexCorrectnessVibe.BoundedBacktracker.Priority

open Regex.Data (BitMatrix BVPos)
open Regex.Backtracker
open Regex.NFA.Semantics.Backtracking (historySlots historySlots_snoc)
open String (Pos)

namespace Regex.Backtracker

/-- Forget the control and position bounds and replay the production history into slots. -/
def projectEntry {s : String} {nfa : NFA} {startPos : Pos s}
    (e : StackEntry (HistoryStrategy s) nfa startPos) : Reference.Config s :=
  ((e.state.val, e.pos.current), historySlots e.update)

private theorem lookup_state {nfa : NFA} (state : Fin nfa.size) :
    nfa.nodes[state.val]? = some nfa[state] :=
  getElem?_pos nfa.nodes state.val state.isLt

/-- `pushNext` prepends exactly the ordered abstract children and leaves the tail alone. -/
theorem project_pushNext {s : String} {nfa : NFA} (wf : nfa.WellFormed) {startPos : Pos s}
    (stack : List (StackEntry (HistoryStrategy s) nfa startPos))
    (update : (HistoryStrategy s).Update) (state : Fin nfa.size) (pos : BVPos startPos) :
    (captureNextAux.pushNext (HistoryStrategy s) nfa wf startPos stack update state pos).map
        projectEntry =
      Reference.children nfa.nodes ((state.val, pos.current), historySlots update) ++
        stack.map projectEntry := by
  simp only [captureNextAux.pushNext, Reference.children, Reference.edges,
    lookup_state (nfa := nfa) state, Option.elim_some]
  split <;> rename_i hn <;>
    simp only [hn, Reference.nodeEdges, projectEntry, List.map_cons, List.map_nil, Option.elim_none,
      Option.elim_some, List.cons_append, List.nil_append]
  case h_5 =>
    rename_i i k
    have he : historySlots ((HistoryStrategy s).write update i pos.current) = _ :=
      historySlots_snoc update i pos.current
    rw [he]
  case h_6 => split <;> simp [projectEntry, *]
  all_goals
    split
    · rename_i h
      have hcur := BVPos.ne_end_iff_current_ne_end.mp h.1
      have ht := h.2
      simp only [BVPos.get] at ht
      simp [projectEntry, hcur, ht]
    · rename_i h
      by_cases hcur : pos.current ≠ s.endPos
      · simp only [dite_eq_left hcur]
        split
        · rename_i ht
          exact (h ⟨BVPos.ne_end_iff_current_ne_end.mpr hcur, ht⟩).elim
        · rfl
      · simp [hcur]

/-- The production worklist traversal, returning the whole accepting entry. -/
def captureNextAuxEndpoint {s : String} (σ : Strategy s) (nfa : NFA) (wf : nfa.WellFormed)
    (startPos : Pos s) (visited : BitMatrix nfa.size (startPos.remainingBytes + 1))
    (stack : List (StackEntry σ nfa startPos)) :
    Option (StackEntry σ nfa startPos) × BitMatrix nfa.size (startPos.remainingBytes + 1) :=
  match stack with
  | [] => (none, visited)
  | ⟨update, state, pos⟩ :: tail =>
    if h : visited.get state pos.index then
      captureNextAuxEndpoint σ nfa wf startPos visited tail
    else
      let visited' := visited.set state pos.index
      have : nfa.size * (startPos.remainingBytes + 1) + 1 - visited'.popcount <
          nfa.size * (startPos.remainingBytes + 1) + 1 - visited.popcount :=
        BitMatrix.popcount_decreasing visited state pos.index h
      if nfa[state].isDone then
        (some ⟨update, state, pos⟩, visited')
      else
        captureNextAuxEndpoint σ nfa wf startPos visited'
          (captureNextAux.pushNext σ nfa wf startPos tail update state pos)
termination_by (nfa.size * (startPos.remainingBytes + 1) + 1 - visited.popcount, stack)

/-- Dropping the endpoint preserves the result and the exact visited matrix. -/
theorem captureNextAuxEndpoint_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (startPos : Pos s) (visited : BitMatrix nfa.size (startPos.remainingBytes + 1))
    (stack : List (StackEntry σ nfa startPos)) :
    let result := captureNextAuxEndpoint σ nfa wf startPos visited stack
    (result.1.map StackEntry.update, result.2) = captureNextAux σ nfa wf startPos visited stack := by
  induction visited, stack using Regex.Backtracker.captureNextAux.induct' σ nfa wf startPos with
  | base visited => simp [captureNextAuxEndpoint, captureNextAux_base]
  | visited visited update state pos tail hm ih =>
    dsimp only
    rw [captureNextAux_visited hm, captureNextAuxEndpoint]
    simpa only [hm, dite_true] using ih
  | done visited update state pos tail hm hd =>
    dsimp only
    rw [captureNextAux_done hm hd, captureNextAuxEndpoint]
    simp [hm, hd]
  | next visited update state pos tail hm hd ih =>
    dsimp only
    rw [captureNextAux_next hm hd, captureNextAuxEndpoint]
    change nfa[state.val] ≠ .done at hd
    simpa [hm, hd] using ih

/-- The unanchored production driver, returning the endpoint of its first successful attempt. -/
public def captureNextEndpoint {s : String} (σ : Strategy s) (nfa : NFA) (wf : nfa.WellFormed)
    (startPos : Pos s) : Option (Pos s × σ.Update) :=
  go (BVPos.start startPos) (BitMatrix.zero _ _)
where
  go (pos : BVPos startPos) (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) :
      Option (Pos s × σ.Update) :=
    match captureNextAuxEndpoint σ nfa wf startPos visited [⟨σ.empty, ⟨nfa.start, wf.start_lt⟩, pos⟩] with
    | (some entry, _) => some (entry.pos.current, entry.update)
    | (none, visited') =>
      if h : pos ≠ s.endBVPos startPos then go (pos.next h) visited' else none
  termination_by pos

theorem captureNextEndpoint_go_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (startPos : Pos s) (pos : BVPos startPos)
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) :
    (captureNextEndpoint.go σ nfa wf startPos pos visited).map Prod.snd =
      Regex.Backtracker.captureNext.go σ nfa wf startPos pos visited := by
  rw [captureNextEndpoint.go, Regex.Backtracker.captureNext.go]
  have he := captureNextAuxEndpoint_erase σ nfa wf startPos visited
    [⟨σ.empty, ⟨nfa.start, wf.start_lt⟩, pos⟩]
  dsimp only at he
  rw [← he]
  cases captureNextAuxEndpoint σ nfa wf startPos visited
    [⟨σ.empty, ⟨nfa.start, wf.start_lt⟩, pos⟩] with
  | mk result visited' =>
    cases result with
    | some result => rfl
    | none =>
      by_cases hp : pos ≠ s.endBVPos startPos
      · simpa only [Prod.fst, Prod.snd, Option.map_none, dite_eq_left hp] using
          captureNextEndpoint_go_erase σ nfa wf startPos (pos.next hp) visited'
      · simp [hp]
termination_by pos

/-- The endpoint driver erases to production for any capture strategy. -/
public theorem captureNextEndpoint_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (startPos : Pos s) :
    (captureNextEndpoint σ nfa wf startPos).map Prod.snd =
      Regex.Backtracker.captureNext σ nfa wf startPos :=
  captureNextEndpoint_go_erase σ nfa wf startPos (BVPos.start startPos) (BitMatrix.zero _ _)

/-- A production bit denotes a visited key only at a valid position at or after the start. -/
def projectSeen {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (k : Reference.Key s) : Prop :=
  ∃ (pc : Fin nfa.size) (p : BVPos startPos), (pc.val, p.current) = k ∧ visited.get pc p.index

theorem projectSeen_zero {s : String} {nfa : NFA} {startPos : Pos s} :
    projectSeen (nfa := nfa) (startPos := startPos) (BitMatrix.zero _ _) = fun _ => False := by
  funext k
  simp [projectSeen]

theorem projectSeen_here {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (pc : Fin nfa.size)
    (p : BVPos startPos) :
    projectSeen (nfa := nfa) visited (pc.val, p.current) ↔ visited.get pc p.index := by
  constructor
  · rintro ⟨j, q, eq, hget⟩
    obtain ⟨hj, hq⟩ := Prod.mk.inj eq
    rwa [Fin.ext hj, BVPos.ext hq] at hget
  · exact fun h => ⟨pc, p, rfl, h⟩

theorem projectSeen_set {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (pc : Fin nfa.size)
    (p : BVPos startPos) : projectSeen (nfa := nfa) (visited.set pc p.index) =
      fun k => k = (pc.val, p.current) ∨ projectSeen (nfa := nfa) visited k := by
  funext k
  apply propext
  constructor
  · rintro ⟨j, q, rfl, hget⟩
    simp only [BitMatrix.get_set, decide_eq_true_eq] at hget
    rcases hget with ⟨rfl, hidx⟩ | hget
    · exact .inl (by rw [BVPos.ext_index hidx])
    · exact .inr ⟨j, q, rfl, hget⟩
  · rintro (rfl | ⟨j, q, eq, hget⟩)
    · exact ⟨pc, p, rfl, BitMatrix.get_set_eq ..⟩
    · exact ⟨j, q, eq, BitMatrix.get_set_of_get hget⟩

private theorem project_accept {s : String} {nfa : NFA} (state : Fin nfa.size) (p : Pos s) :
    Reference.accept nfa.nodes (state.val, p) = nfa[state].isDone := by
  simp only [Reference.accept, lookup_state (nfa := nfa) state, Option.any_some]

/-- The bounded production traversal is a priority batch of reference configurations. -/
theorem captureNextAuxEndpoint_run {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (startPos : Pos s) (visited : BitMatrix nfa.size (startPos.remainingBytes + 1))
    (stack : List (StackEntry (HistoryStrategy s) nfa startPos)) :
    let result := captureNextAuxEndpoint (HistoryStrategy s) nfa wf startPos visited stack
    Priority.Batch Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes)
      (projectSeen (nfa := nfa) visited) (stack.map projectEntry) (result.1.map projectEntry)
      (projectSeen (nfa := nfa) result.2) := by
  induction visited, stack using Regex.Backtracker.captureNextAux.induct' (HistoryStrategy s) nfa wf startPos with
  | base visited =>
    simp only [captureNextAuxEndpoint, List.map_nil, Option.map_none]
    exact .empty
  | visited visited update state pos tail hm ih =>
    dsimp only
    rw [captureNextAuxEndpoint]
    simp only [hm, dite_true, List.map_cons]
    exact .skip ((projectSeen_here (nfa := nfa) visited state pos).mpr hm) ih
  | done visited update state pos tail hm hd =>
    dsimp only
    rw [captureNextAuxEndpoint]
    have hd' : nfa[state].isDone = true := by simpa using hd
    simp only [hm, Bool.false_eq_true, dite_false, List.map_cons, hd', ite_true,
      Option.map_some, projectSeen_set]
    exact .found (fun h => hm ((projectSeen_here (nfa := nfa) visited state pos).mp h))
      ((project_accept (nfa := nfa) state pos.current).trans hd')
  | next visited update state pos tail hm hd ih =>
    dsimp only at ih ⊢
    rw [project_pushNext wf, projectSeen_set] at ih
    rw [captureNextAuxEndpoint]
    have hd' : nfa[state].isDone = false := by simpa using hd
    simp only [hm, List.map_cons, hd', Bool.false_eq_true, ite_false]
    exact .step (fun h => hm ((projectSeen_here (nfa := nfa) visited state pos).mp h))
      ((project_accept (nfa := nfa) state pos.current).trans hd') ih

end Regex.Backtracker
