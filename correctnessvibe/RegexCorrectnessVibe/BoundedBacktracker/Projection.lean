module

import all Regex.Backtracker.Basic
import all Regex.Data.BitMatrix
import all Regex.Data.BVPos
import all RegexCorrectness.Backtracker.Basic
public import Regex.Backtracker.Basic
public import RegexCorrectnessVibe.Backtracking.Slots
public import RegexCorrectnessVibe.BoundedBacktracker.Priority

open Regex.Data (BitMatrix BVPos)
open Regex.Backtracker
open Regex.NFA.Semantics.Backtracking (Slots historySlots historySlots_snoc)
open String (Pos)

namespace Regex.NFA.Semantics.BoundedBacktracker

@[expose] public section

abbrev Thread (nfa : NFA) (s : String) := Fin nfa.size × Pos s × Slots s

/-- Ordered successors before the visited check, expressed using ordinary string positions. -/
def childrenOf {s : String} {nfa : NFA} (p : Pos s) (slots : Slots s) :
    (node : NFA.Node) → node.inBounds nfa.size → List (Thread nfa s)
  | .done, _ | .fail, _ => []
  | .epsilon k, hk => [(⟨k, hk⟩, p, slots)]
  | .split k l, hk => [(⟨k, hk.1⟩, p, slots), (⟨l, hk.2⟩, p, slots)]
  | .save i k, hk => [(⟨k, hk⟩, p, fun j => if j = i then some p else slots j)]
  | .anchor a k, hk => if a.test p then [(⟨k, hk⟩, p, slots)] else []
  | .char c k, hk =>
    if h : p ≠ s.endPos then
      if p.get h = c then [(⟨k, hk⟩, p.next h, slots)] else []
    else []
  | .sparse cs k, hk =>
    if h : p ≠ s.endPos then
      if p.get h ∈ cs then [(⟨k, hk⟩, p.next h, slots)] else []
    else []

def children {s : String} {nfa : NFA} (wf : nfa.WellFormed) (t : Thread nfa s) :
    List (Thread nfa s) :=
  childrenOf t.2.1 t.2.2 nfa[t.1] (wf.inBounds t.1 t.1.isLt)

end

/-- Erase the position bound and replay the production history into slots. -/
def projectEntry {s : String} {nfa : NFA} {startPos : Pos s}
    (e : StackEntry (HistoryStrategy s) nfa startPos) : Thread nfa s :=
  (e.state, e.pos.current, historySlots e.update)

/-- `pushNext` prepends exactly the ordered abstract children and leaves the tail alone. -/
theorem project_pushNext {s : String} {nfa : NFA} (wf : nfa.WellFormed) {startPos : Pos s}
    (stack : List (StackEntry (HistoryStrategy s) nfa startPos))
    (update : (HistoryStrategy s).Update) (state : Fin nfa.size) (pos : BVPos startPos) :
    (captureNextAux.pushNext (HistoryStrategy s) nfa wf startPos stack update state pos).map
        projectEntry =
      children wf (state, pos.current, historySlots update) ++ stack.map projectEntry := by
  simp only [children, captureNextAux.pushNext]
  split <;> rename_i hn <;> rw! [hn] <;>
    simp only [childrenOf, projectEntry, List.map_cons, List.cons_append, List.nil_append]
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

@[expose] public section

abbrev Key (nfa : NFA) (s : String) := Fin nfa.size × Pos s

def threadKey {s : String} {nfa : NFA} (t : Thread nfa s) : Key nfa s := (t.1, t.2.1)

def accepts {s : String} {nfa : NFA} (k : Key nfa s) : Bool := nfa[k.1].isDone

end

/-- A production bit denotes a visited key only at a valid position at or after the start. -/
def projectSeen {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (k : Key nfa s) : Prop :=
  ∃ p : BVPos startPos, p.current = k.2 ∧ visited.get k.1 p.index

theorem projectSeen_zero {s : String} {nfa : NFA} {startPos : Pos s} :
    projectSeen (nfa := nfa) (startPos := startPos) (BitMatrix.zero _ _) = fun _ => False := by
  funext k
  simp [projectSeen]

theorem projectSeen_here {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (pc : Fin nfa.size)
    (p : BVPos startPos) : projectSeen (nfa := nfa) visited (pc, p.current) ↔ visited.get pc p.index := by
  constructor
  · rintro ⟨q, hq, hget⟩
    have hp : q = p := BVPos.ext hq
    exact hp ▸ hget
  · exact fun h => ⟨p, rfl, h⟩

private theorem bvIndex_injective {s : String} {startPos : Pos s} {p q : BVPos startPos}
    (h : p.index = q.index) : p = q := by
  have hi := congrArg Fin.val h
  change p.current.offset.byteIdx - startPos.offset.byteIdx =
    q.current.offset.byteIdx - startPos.offset.byteIdx at hi
  have hp : startPos.offset.byteIdx ≤ p.current.offset.byteIdx := p.le
  have hq : startPos.offset.byteIdx ≤ q.current.offset.byteIdx := q.le
  apply BVPos.ext
  apply Pos.ext
  apply String.Pos.Raw.ext
  omega

theorem projectSeen_set {s : String} {nfa : NFA} {startPos : Pos s}
    (visited : BitMatrix nfa.size (startPos.remainingBytes + 1)) (pc : Fin nfa.size)
    (p : BVPos startPos) : projectSeen (nfa := nfa) (visited.set pc p.index) =
      fun k => k = (pc, p.current) ∨ projectSeen (nfa := nfa) visited k := by
  funext k
  apply propext
  constructor
  · rintro ⟨q, hq, hget⟩
    simp only [BitMatrix.get_set, decide_eq_true_eq] at hget
    rcases hget with ⟨hpc, hidx⟩ | hget
    · exact .inl (Prod.ext hpc.symm (hq.symm.trans (congrArg BVPos.current (bvIndex_injective hidx)).symm))
    · exact .inr ⟨q, hq, hget⟩
  · rintro (rfl | ⟨q, hq, hget⟩)
    · exact ⟨p, rfl, BitMatrix.get_set_eq ..⟩
    · exact ⟨q, hq, BitMatrix.get_set_of_get hget⟩

/-- The bounded production traversal is a priority worklist run on projected threads. -/
theorem captureNextAuxEndpoint_run {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (startPos : Pos s) (visited : BitMatrix nfa.size (startPos.remainingBytes + 1))
    (stack : List (StackEntry (HistoryStrategy s) nfa startPos)) :
    let result := captureNextAuxEndpoint (HistoryStrategy s) nfa wf startPos visited stack
    Priority.Run threadKey accepts (children wf) (projectSeen (nfa := nfa) visited)
      (stack.map projectEntry) (result.1.map projectEntry) (projectSeen (nfa := nfa) result.2) := by
  induction visited, stack using Regex.Backtracker.captureNextAux.induct' (HistoryStrategy s) nfa wf startPos with
  | base visited =>
    simpa [captureNextAuxEndpoint] using
      (Priority.Run.empty (key := threadKey) (accept := accepts) (children := children wf)
        (seen := projectSeen (nfa := nfa) visited))
  | visited visited update state pos tail hm ih =>
    dsimp only
    rw [captureNextAuxEndpoint]
    simpa only [hm, dite_true, List.map_cons] using
      (Priority.Run.skip (t := projectEntry ⟨update, state, pos⟩)
        ((projectSeen_here (nfa := nfa) visited state pos).mpr hm) ih)
  | done visited update state pos tail hm hd =>
    dsimp only
    rw [captureNextAuxEndpoint]
    have hd' : nfa[state].isDone = true := by simpa using hd
    simp only [hm, Bool.false_eq_true, dite_false, List.map_cons, hd', ite_true,
      Option.map_some, projectSeen_set]
    exact .found (fun h => hm ((projectSeen_here (nfa := nfa) visited state pos).mp h)) hd'
  | next visited update state pos tail hm hd ih =>
    dsimp only at ih ⊢
    rw [project_pushNext wf, projectSeen_set] at ih
    rw [captureNextAuxEndpoint]
    have hd' : nfa[state].isDone = false := by simpa using hd
    simp only [hm, List.map_cons, hd', Bool.false_eq_true, ite_false]
    exact .step (fun h => hm ((projectSeen_here (nfa := nfa) visited state pos).mp h)) hd' ih

end Regex.NFA.Semantics.BoundedBacktracker
