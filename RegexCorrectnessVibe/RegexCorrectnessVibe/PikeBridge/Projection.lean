module

import all Regex.VM.Basic
import all Regex.Data.SparseSet.Basic
import all RegexCorrectness.VM.EpsilonClosure.Basic
import all RegexCorrectness.Data.SparseSet
public import RegexCorrectnessVibe.PikeBridge.Closure
public import RegexCorrectnessVibe.OrderedCompile
import all RegexCorrectnessVibe.PikeBridge.Closure

/-!
# Production PikeVM projection

Extract dense frontier order and slot values from actual search states.
Refine epsilon closure and a single consuming step to the abstract worklist.
-/

open String (Pos)
open Regex (NFA HistoryStrategy)
open Regex.VM (εStack εClosure)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

/-- Replay the VM history as the slot function used by `explore`. -/
def historySlots {s : String} (h : List (Nat × Pos s)) : Slots s :=
  h.foldl (fun slots (i, p) j => if j = i then some p else slots j) (fun _ => none)

@[simp] theorem historySlots_snoc {s : String} (h : List (Nat × Pos s)) (i : Nat) (p : Pos s) :
    historySlots (h ++ [(i, p)]) = fun j => if j = i then some p else historySlots h j := by
  simp [historySlots, List.foldl_append]

private def projectStack {s : String} {nfa : NFA} (stack : εStack (HistoryStrategy s) nfa) : List (Thread s) :=
  stack.map fun (h, pc) => (pc.val, historySlots h)

/-- The actual VM push step has the exact order and capture effect of the
reference epsilon edges, including the untouched continuation stack. -/
private theorem pushNext_projects {s : String} (nfa : NFA) (p : Pos s) (node : NFA.Node)
    (hb : node.inBounds nfa.size) (h : List (Nat × Pos s)) (stack : εStack (HistoryStrategy s) nfa) :
    projectStack (εClosure.pushNext (HistoryStrategy s) nfa p node hb h stack) =
      epsilonChildren p (historySlots h) (fromNode node) ++ projectStack stack := by
  cases node <;> simp [εClosure.pushNext, epsilonChildren, fromNode, projectStack, Regex.HistoryStrategy.write_def]
  split <;> simp

private def seenStates {n : Nat} (states : Regex.Data.SparseSet n) (i : Nat) : Prop :=
  ∃ j : Fin n, j.val = i ∧ j ∈ states

private theorem seenStates_fin {n : Nat} (states : Regex.Data.SparseSet n) (i : Fin n) :
    seenStates states i.val ↔ i ∈ states := by
  constructor
  · rintro ⟨j, h, hj⟩
    have eq : j = i := Fin.ext h
    exact eq ▸ hj
  · exact fun hi => ⟨i, rfl, hi⟩

private theorem seenStates_insert {n : Nat} (states : Regex.Data.SparseSet n) (i : Fin n) (hi : i ∉ states) :
    seenStates (states.insert i hi) = (fun j => j = i.val ∨ seenStates states j) := by
  funext j
  apply propext
  constructor
  · rintro ⟨k, rfl, hk⟩
    rcases Regex.Data.SparseSet.eq_or_mem_of_mem_insert hk with rfl | hm
    · exact .inl rfl
    · exact .inr ⟨k, rfl, hm⟩
  · rintro (rfl | ⟨k, rfl, hk⟩)
    · exact ⟨i, rfl, Regex.Data.SparseSet.mem_insert hi⟩
    · exact ⟨k, rfl, Regex.Data.SparseSet.mem_insert_of_mem hi hk⟩

private def frames {s : String} {nfa : NFA} (st : Regex.VM.SearchState (HistoryStrategy s) nfa) :
    List (Thread s) :=
  List.ofFn fun j : Fin st.states.count =>
    let pc := st.states[j.val]
    (pc.val, historySlots st.updates[pc.val])

/-- Projection of the real dense frontier, in insertion order. The accept
sentinel is retained: the VM must stop consuming lower-priority threads at it. -/
private def readyFrame {s : String} {nfa : NFA} (st : Regex.VM.SearchState (HistoryStrategy s) nfa) :
    List (Thread s) :=
  (frames st).filter fun t => ((fromNFA nfa).code[t.1]?).any Control.onFrontier

private theorem fromNFA_get? (nfa : NFA) (pc : Fin nfa.size) :
    (fromNFA nfa).code[pc.val]? = some (fromNode nfa[pc]) := by
  simp [fromNFA, NFA.get_eq_nodes_get, show pc.val < nfa.nodes.size from pc.isLt]

private theorem frames_insert {s : String} {nfa : NFA}
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) (pc : Fin nfa.size) (hm : pc ∉ st.states)
    (u : (HistoryStrategy s).Update) (write : Bool) :
    let updates := if write then st.updates.set pc.val u pc.isLt else st.updates
    frames (nfa := nfa) ⟨st.states.insert pc hm, updates⟩ = frames st ++
      [(pc.val, historySlots (if write then u else st.updates[pc.val]))] := by
  let v := if write then st.updates.set pc.val u pc.isLt else st.updates
  have count_eq : (st.states.insert pc hm).count = st.states.count + 1 := rfl
  have old (i : Nat) (hi : i < st.states.count) :
      (st.states.insert pc hm)[i] = st.states[i] := by
    have hset := Regex.Data.SparseSet.lt_of_not_mem pc hm
    change (st.states.dense.set st.states.count pc hset)[i] = st.states.dense[i]
    exact Vector.getElem_set_ne hset (Nat.lt_of_lt_of_le hi st.states.le_count) (by omega)
  have fresh : (st.states.insert pc hm)[st.states.count] = pc := by
    have hset := Regex.Data.SparseSet.lt_of_not_mem pc hm
    change (st.states.dense.set st.states.count pc hset)[st.states.count] = pc
    simp
  have keep (i : Nat) (hi : i < st.states.count) :
      v[(st.states[i]).val] = st.updates[(st.states[i]).val] := by
    have hn : pc ≠ st.states[i] := fun h => hm (h ▸ Regex.Data.SparseSet.mem_get hi)
    cases write <;> simp [v, Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne hn)]
  have new : v[pc.val] = if write then u else st.updates[pc.val] := by
    cases write <;> simp [v]
  change List.ofFn (fun j : Fin (st.states.count + 1) =>
    let k := (st.states.insert pc hm)[j.val]
    (k.val, historySlots v[k.val])) = _
  rw [List.ofFn_succ_last]
  simp [frames, old, fresh, keep, new]

private theorem readyFrame_insert {s : String} {nfa : NFA}
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) (pc : Fin nfa.size) (hm : pc ∉ st.states)
    (u : (HistoryStrategy s).Update) :
    let node := nfa[pc]
    let updates := if εClosure.writeUpdate node then st.updates.set pc.val u pc.isLt else st.updates
    readyFrame (nfa := nfa) ⟨st.states.insert pc hm, updates⟩ = readyFrame st ++
      (if (fromNode node).onFrontier then [(pc.val, historySlots u)] else []) := by
  dsimp only
  unfold readyFrame
  rw [frames_insert, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, fromNFA_get?, Option.any_some]
  cases eq : nfa[pc] <;> simp [εClosure.writeUpdate, fromNode, Control.onFrontier]


/-- Refines production epsilon closure, including the exact order of the
retained frontier and the slot state of each retained thread. -/
private theorem epsilonClosure_projectsFrame {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s)
    (matched : Option (HistoryStrategy s).Update) (next : Regex.VM.SearchState (HistoryStrategy s) nfa)
    (stack : εStack (HistoryStrategy s) nfa) :
    let out := εClosure (HistoryStrategy s) nfa wf p matched next stack
    ClosureFrameRun (fromNFA nfa).code p (seenStates next.states) (matched.map historySlots)
      (readyFrame next) (projectStack stack) (seenStates out.2.states) (out.1.map historySlots) (readyFrame out.2) := by
  induction matched, next, stack using Regex.VM.εClosure.induct' (HistoryStrategy s) nfa wf p with
  | base matched next =>
    rw [Regex.VM.εClosure.base]
    exact .done _ _ _
  | visited matched next update state stack hmem ih =>
    rw [εClosure, dite_eq_left hmem]
    exact .skip ((seenStates_fin _ _).mpr hmem) ih
  | not_visited matched next update state stack hmem node matched' states' updates' ih =>
    have hr := readyFrame_insert next state hmem update
    cases next
    rw [εClosure, dite_eq_right hmem]
    dsimp only at ih hr ⊢
    have atPC := fromNFA_get? nfa state
    have hpush := pushNext_projects nfa p nfa[state] (wf.inBounds _ state.isLt) update stack
    dsimp only [node, states', updates'] at ih
    rw [hpush, seenStates_insert, hr] at ih
    have hm : ((if nfa[state] = NFA.Node.done then matched <|> some update else matched).map historySlots) =
        (if (fromNode nfa[state]).isAccept then matched.map historySlots <|> some (historySlots update)
          else matched.map historySlots) := by
      cases eq : nfa[state] <;> cases matched <;> simp [fromNode, Control.isAccept]
    rw [hm] at ih
    apply ClosureFrameRun.visit (fun h => hmem ((seenStates_fin _ _).mp h)) atPC
    simp only [NFA.Node.isDone_def, decide_eq_true_eq]
    dsimp only [matched'] at ih
    exact ih

/-- A consuming thread either leaves the next frontier alone or seeds its
ordered closure at the next position with that thread's capture history. -/
private theorem stepChar_projectsFrame {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (ne : p ≠ s.endPos) (updates : Vector (HistoryStrategy s).Update nfa.size)
    (next : Regex.VM.SearchState (HistoryStrategy s) nfa) (pc : Fin nfa.size) :
    let out := Regex.VM.stepChar (HistoryStrategy s) nfa wf p ne updates next pc
    match (fromNode nfa[pc]).consumeTarget p ne with
    | none => out.1.map historySlots = none ∧
        seenStates out.2.states = seenStates next.states ∧ readyFrame out.2 = readyFrame next
    | some k => ClosureFrameRun (fromNFA nfa).code (p.next ne) (seenStates next.states) none
        (readyFrame next) [(k, historySlots updates[pc])] (seenStates out.2.states)
        (out.1.map historySlots) (readyFrame out.2) := by
  let target : Option (Fin nfa.size) :=
    match hn : nfa[pc] with
    | .char c k => if p.get ne = c then some ⟨k, wf.inBounds' pc pc.isLt hn⟩ else none
    | .sparse cs k => if p.get ne ∈ cs then some ⟨k, wf.inBounds' pc pc.isLt hn⟩ else none
    | _ => none
  have ht : target.map Fin.val = (fromNode nfa[pc]).consumeTarget p ne := by
    dsimp only [target]
    split
    · rename_i he
      conv => rhs; rw [he]; simp only [fromNode, Control.consumeTarget]
      split <;> simp_all
    · rename_i he
      conv => rhs; rw [he]; simp only [fromNode, Control.consumeTarget]
      split <;> simp_all
    · cases he : nfa[pc] <;> simp_all [fromNode, Control.consumeTarget]
  have out : Regex.VM.stepChar (HistoryStrategy s) nfa wf p ne updates next pc =
      target.elim (none, next) (fun k =>
        εClosure (HistoryStrategy s) nfa wf (p.next ne) none next [(updates[pc], k)]) := by
    clear ht
    unfold Regex.VM.stepChar
    dsimp only
    split
    · rename_i k h
      have htgt : target = some k := h
      rw [htgt]
      rfl
    · rename_i h
      have htgt : target = none := h
      rw [htgt]
      rfl
  dsimp only
  rw [← ht, out]
  cases target with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some k => exact epsilonClosure_projectsFrame nfa wf (p.next ne) none next [(updates[pc], k)]


/-- A real consuming step appends exactly its contribution to the first
result represented by an already populated next frontier. -/
private theorem stepChar_preserves_resume {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (ne : p ≠ s.endPos) (updates : Vector (HistoryStrategy s).Update nfa.size)
    (next : Regex.VM.SearchState (HistoryStrategy s) nfa) (pc : Fin nfa.size)
    (notAccept : (fromNode nfa[pc]).isAccept = false)
    (inv : FrontierCoverage (fromNFA nfa).code (p.next ne) [] (seenStates next.states) (readyFrame next)) :
    let code := (fromNFA nfa).code
    let out := Regex.VM.stepChar (HistoryStrategy s) nfa wf p ne updates next pc
    FrontierCoverage code (p.next ne) [] (seenStates out.2.states) (readyFrame out.2) ∧
      frameFirst (resumeFrame code (p.next ne)) (readyFrame out.2) =
        (frameFirst (resumeFrame code (p.next ne)) (readyFrame next) <|>
          resumeFrame code p (pc.val, historySlots updates[pc])) := by
  have hstep := stepChar_projectsFrame nfa wf p ne updates next pc
  dsimp only at hstep ⊢
  have value : resumeFrame (fromNFA nfa).code p (pc.val, historySlots updates[pc]) =
      ((fromNode nfa[pc]).consumeTarget p ne).bind (fun j =>
        (explore (fromNFA nfa).code (budget (fromNFA nfa).code.size (p.next ne) [])
          j (p.next ne) [] (historySlots updates[pc])).first) := by
    simp only [resumeFrame, fromNFA_get? nfa pc, Option.any_some, notAccept,
      Bool.false_eq_true, ite_false, dite_eq_left ne, Option.bind_some]
  rw [value]
  cases ht : (fromNode nfa[pc]).consumeTarget p ne with
  | none =>
    rw [ht] at hstep
    obtain ⟨_, seenEq, readyEq⟩ := hstep
    rw [seenEq, readyEq]
    exact ⟨inv, by simp⟩
  | some j =>
    rw [ht] at hstep
    obtain ⟨cov, eq⟩ := hstep.toBatch.preserves_resume inv
    refine ⟨cov, ?_⟩
    simpa [firstThread] using eq

private theorem stepChar_accept_eq {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (ne : p ≠ s.endPos) (updates : Vector (HistoryStrategy s).Update nfa.size)
    (next : Regex.VM.SearchState (HistoryStrategy s) nfa) (pc : Fin nfa.size)
    (emptyAccept : frameFirst (acceptAt (fromNFA nfa).code (p.next ne)) (readyFrame next) = none) :
    let out := Regex.VM.stepChar (HistoryStrategy s) nfa wf p ne updates next pc
    frameFirst (acceptAt (fromNFA nfa).code (p.next ne)) (readyFrame out.2) =
      out.1.map fun h => (p.next ne, historySlots h) := by
  have hs := stepChar_projectsFrame nfa wf p ne updates next pc
  dsimp only at hs ⊢
  split at hs
  · obtain ⟨h, _, he⟩ := hs
    have hm := congrArg (Option.map (fun caps => (p.next ne, caps))) h
    rw [he, emptyAccept]
    simpa only [Option.map_none, Option.map_map, Function.comp_def] using hm.symm
  · simpa only [Option.map_map, Function.comp_def] using hs.accept_eq emptyAccept

private theorem frames_drop_cons {s : String} {nfa : NFA}
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) (i : Nat) (hi : i < st.states.count) :
    let pc := st.states[i]
    (frames st).drop i = (pc.val, historySlots st.updates[pc.val]) :: (frames st).drop (i + 1) := by
  have h : i < (frames st).length := by simpa [frames] using hi
  rw [List.drop_eq_getElem_cons h]
  simp [frames]

private theorem frames_drop_count {s : String} {nfa : NFA}
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) : (frames st).drop st.states.count = [] := by
  apply List.drop_eq_nil_of_le
  simp [frames]

private theorem resumeFrame_readyFrame {s : String} {nfa : NFA} (p : Pos s)
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) :
    frameFirst (resumeFrame (fromNFA nfa).code p) (readyFrame st) =
      frameFirst (resumeFrame (fromNFA nfa).code p) (frames st) := by
  unfold readyFrame
  apply frameFirst_filter
  intro t ht
  unfold resumeFrame
  cases hi : (fromNFA nfa).code[t.1]? with
  | none => simp
  | some inst =>
    cases inst <;> simp_all [Control.onFrontier, Control.isAccept, Control.consumeTarget]

private theorem acceptAt_readyFrame {s : String} {nfa : NFA} (p : Pos s)
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) :
    frameFirst (acceptAt (fromNFA nfa).code p) (readyFrame st) =
      frameFirst (acceptAt (fromNFA nfa).code p) (frames st) := by
  unfold readyFrame
  apply frameFirst_filter
  intro t ht
  unfold acceptAt
  cases hi : (fromNFA nfa).code[t.1]? with
  | none => simp
  | some inst => cases inst <;> simp_all [Control.onFrontier, Control.isAccept]

private theorem frames_of_empty {s : String} {nfa : NFA}
    (st : Regex.VM.SearchState (HistoryStrategy s) nfa) (h : st.states.isEmpty) : frames st = [] := by
  have hc : st.states.count = 0 := by simpa [Regex.Data.SparseSet.isEmpty] using h
  apply List.eq_nil_of_length_eq_zero
  simpa [frames] using hc

private theorem seenStates_of_empty {n : Nat} {st : Regex.Data.SparseSet n} (h : st.isEmpty) :
    seenStates st = (fun _ => False) := by
  funext j
  apply propext
  exact ⟨fun ⟨i, _, hm⟩ => Regex.Data.SparseSet.not_mem_of_isEmpty h hm, False.elim⟩

end Regex.Data.Expr.Ordered

end
