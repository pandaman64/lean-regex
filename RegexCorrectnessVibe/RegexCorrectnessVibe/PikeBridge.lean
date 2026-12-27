module

import all Regex.VM.Basic
import all Regex.Data.SparseSet.Basic
import all RegexCorrectnessVibe.AnchoredVM
import all RegexCorrectness.VM.EpsilonClosure.Basic
import all RegexCorrectness.Data.SparseSet
public import RegexCorrectnessVibe.RepeatTreeEq

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

private theorem isSome_choice {α : Type} (a b : Option α) :
    (a <|> b).isSome = (a.isSome || b.isSome) := by cases a <;> rfl

/-- Full capture state retained by ordered search. Writes only affect the
payload, not whether a suffix succeeds. -/
theorem explore_isSome_slots {s : String} (code : Array Control) (fuel pc : Nat)
    (p : Pos s) (seen : List Nat) (a b : Slots s) :
    (explore code fuel pc p seen a).first.isSome = (explore code fuel pc p seen b).first.isSome := by
  induction fuel generalizing pc p seen a b with
  | zero => rfl
  | succ fuel ih =>
    by_cases hv : pc ∈ seen
    · simp [explore, hv, Linden.Tree.first]
    cases h : code[pc]? with
    | none => simp [explore, hv, h, Linden.Tree.first]
    | some node =>
      cases node <;> simp only [explore, hv, ite_false, h, Linden.Tree.first, isSome_choice] <;> try rfl
      · exact ih _ _ _ _ _
      · rw [ih _ _ _ a b, ih _ _ _ a b]
      · split <;> first | exact ih _ _ _ _ _ | rfl
      · split
        next hp => split <;> first | exact ih _ _ _ _ _ | rfl
        next => rfl
      · split
        next hp => split <;> first | exact ih _ _ _ _ _ | rfl
        next => rfl
      · exact ih _ _ _ _ _

abbrev Thread (s : String) := Nat × Slots s

/-- Observe the first successful continuation in an ordered list of threads.
Each entry here uses the same path history, position and fuel. -/
def firstThread {s : String} (code : Array Control) (fuel : Nat) (p : Pos s) (seen : List Nat) :
    List (Thread s) → Option (Pos s × Slots s)
  | [] => none
  | (pc, caps) :: rest => (explore code fuel pc p seen caps).first <|> firstThread code fuel p seen rest

/-- Removing a later duplicate keeps the *whole* first result, not merely
its endpoint or success bit. The common visited history is essential. -/
theorem firstThread_drop_later {s : String} (code : Array Control) (fuel pc : Nat)
    (p : Pos s) (seen : List Nat) (a b : Slots s) (before between after : List (Thread s)) :
    firstThread code fuel p seen (before ++ (pc, a) :: between ++ (pc, b) :: after) =
      firstThread code fuel p seen (before ++ (pc, a) :: between ++ after) := by
  induction before with
  | nil =>
    simp only [List.nil_append, List.cons_append, firstThread]
    cases ha : (explore code fuel pc p seen a).first with
    | some result => simp
    | none =>
      have hb := explore_isSome_slots code fuel pc p seen a b
      rw [ha] at hb
      have hnone : (explore code fuel pc p seen b).first = none := by
        cases hx : (explore code fuel pc p seen b).first <;> simp_all
      change firstThread code fuel p seen (between ++ (pc, b) :: after) =
        firstThread code fuel p seen (between ++ after)
      induction between with
      | nil => simp [firstThread, hnone]
      | cons t between ih =>
        rcases t with ⟨j, caps⟩
        simp only [List.cons_append, firstThread, ih]
  | cons t before ih =>
    rcases t with ⟨j, caps⟩
    simp only [List.cons_append, firstThread, ih]

/-- SparseSet lookup is not involved in this local correspondence. These
are the ordered epsilon successors before visited-state pruning. -/
def epsilonChildren {s : String} (p : Pos s) (slots : Slots s) : Control → List (Thread s)
  | .jump next => [(next, slots)]
  | .choice l r => [(l, slots), (r, slots)]
  | .anchor a next => if a.test p then [(next, slots)] else []
  | .write i next => [(next, fun j => if j = i then some p else slots j)]
  | _ => []

/-- Replay the VM history as the slot function used by `explore`. -/
def historySlots {s : String} (h : List (Nat × Pos s)) : Slots s :=
  h.foldl (fun slots (i, p) j => if j = i then some p else slots j) (fun _ => none)

@[simp] theorem historySlots_snoc {s : String} (h : List (Nat × Pos s)) (i : Nat) (p : Pos s) :
    historySlots (h ++ [(i, p)]) = fun j => if j = i then some p else historySlots h j := by
  simp [historySlots, List.foldl_append]

open Regex (NFA HistoryStrategy)
open Regex.VM (εStack εClosure)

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

def Control.isAccept : Control → Bool
  | .accept => true
  | _ => false

/-- An epsilon-closure run projected onto state membership and the first
accepting capture payload. The stack order is explicit; character and class
controls do not step here. -/
inductive ClosureRun {s : String} (code : Array Control) (p : Pos s) :
    (Nat → Prop) → Option (Slots s) → List (Thread s) → (Nat → Prop) → Option (Slots s) → Prop where
  | done (seen : Nat → Prop) (matched : Option (Slots s)) :
    ClosureRun code p seen matched [] seen matched
  | skip {seen matched pc slots rest seen' matched'} (h : seen pc)
      (tail : ClosureRun code p seen matched rest seen' matched') :
    ClosureRun code p seen matched ((pc, slots) :: rest) seen' matched'
  | visit {seen matched pc slots rest seen' matched' inst} (h : ¬seen pc)
      (atPC : code[pc]? = some inst)
      (tail : ClosureRun code p (fun i => i = pc ∨ seen i)
        (if inst.isAccept then matched <|> some slots else matched)
        (epsilonChildren p slots inst ++ rest) seen' matched') :
    ClosureRun code p seen matched ((pc, slots) :: rest) seen' matched'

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

/-- The production epsilon closure realizes the reference ordered worklist
relation on seen states and the winning accept at this input position. This
does not yet relate character frontiers or path-local visited histories. -/
private theorem epsilonClosure_projects {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s)
    (matched : Option (HistoryStrategy s).Update) (next : Regex.VM.SearchState (HistoryStrategy s) nfa)
    (stack : εStack (HistoryStrategy s) nfa) :
    let out := εClosure (HistoryStrategy s) nfa wf p matched next stack
    ClosureRun (fromNFA nfa).code p (seenStates next.states) (matched.map historySlots)
      (projectStack stack) (seenStates out.2.states) (out.1.map historySlots) := by
  induction matched, next, stack using Regex.VM.εClosure.induct' (HistoryStrategy s) nfa wf p with
  | base matched next =>
    rw [Regex.VM.εClosure.base]
    exact .done _ _
  | visited matched next update state stack hmem ih =>
    rw [εClosure, dite_eq_left hmem]
    exact .skip ((seenStates_fin _ _).mpr hmem) ih
  | not_visited matched next update state stack hmem node matched' states' updates' ih =>
    cases next
    rw [εClosure, dite_eq_right hmem]
    dsimp only at ih ⊢
    have atPC : (fromNFA nfa).code[state.val]? = some (fromNode nfa[state]) := by
      simp [fromNFA, NFA.get_eq_nodes_get, show state.val < nfa.nodes.size from state.isLt]
    have hpush := pushNext_projects nfa p nfa[state] (wf.inBounds _ state.isLt) update stack
    rw [hpush, seenStates_insert] at ih
    have hm : ((if nfa[state] = NFA.Node.done then matched <|> some update else matched).map historySlots) =
        (if (fromNode nfa[state]).isAccept then matched.map historySlots <|> some (historySlots update)
          else matched.map historySlots) := by
      cases eq : nfa[state] <;> cases matched <;> simp [fromNode, Control.isAccept]
    rw [hm] at ih
    apply ClosureRun.visit (fun h => hmem ((seenStates_fin _ _).mp h)) atPC
    simp only [NFA.Node.isDone_def, decide_eq_true_eq]
    dsimp only [node, matched', states', updates'] at ih
    exact ih

theorem ClosureRun.deterministic {s : String} {code : Array Control} {p : Pos s}
    {seen a pending end₁ end₂ out₁ out₂}
    (left : ClosureRun code p seen a pending end₁ out₁)
    (right : ClosureRun code p seen a pending end₂ out₂) : end₁ = end₂ ∧ out₁ = out₂ := by
  induction left generalizing end₂ out₂ with
  | done => cases right; exact ⟨rfl, rfl⟩
  | skip h tail ih =>
    cases right with
    | skip _ r => exact ih r
    | visit hn _ _ => contradiction
  | visit hn atPC tail ih =>
    cases right with
    | skip h _ => contradiction
    | visit _ atPC' r =>
      have same := Option.some.inj (atPC.symm.trans atPC')
      cases same
      exact ih r

/-- At end of input the anchored driver is exactly the abstract epsilon
worklist run, including the winning capture state. No character frontier
is used in this boundary case. -/
theorem captureAnchored_end_refinesClosure {s : String} (nfa : NFA) (wf : nfa.WellFormed) :
    ∃ seen, ClosureRun (fromNFA nfa).code s.endPos (fun _ => False) none
      [(nfa.start, fun _ => none)] seen
      ((Regex.VM.captureAnchored (HistoryStrategy s) nfa wf s.endPos).map historySlots) := by
  let init : Regex.VM.SearchState (HistoryStrategy s) nfa := ⟨.empty, Vector.replicate nfa.size []⟩
  let start : εStack (HistoryStrategy s) nfa := [([], ⟨nfa.start, wf.start_lt⟩)]
  have closure := epsilonClosure_projects nfa wf s.endPos none init start
  have hinit : seenStates init.states = (fun _ => False) := by
    funext j
    apply propext
    constructor
    · rintro ⟨i, _, hi⟩
      simp [init, Regex.Data.SparseSet.mem, Regex.Data.SparseSet.empty] at hi
    · exact False.elim
  rw [hinit] at closure
  have hout : Regex.VM.captureAnchored (HistoryStrategy s) nfa wf s.endPos =
      (εClosure (HistoryStrategy s) nfa wf s.endPos none init start).1 := by
    unfold Regex.VM.captureAnchored
    dsimp only
    rw [Regex.VM.captureAnchored.go]
    simp [init, start, Regex.HistoryStrategy.empty_def]
  rw [hout]
  exact ⟨_, closure⟩

/-- In the branch-free fragment, at end of input the abstract closure
follows a single path and returns the first DFS leaf with identical slots. -/
private theorem explore_end_buildsClosure {s : String} {code : Array Control}
    (closed : Closed code) (noChoice : ∀ (i l r : Nat), code[i]? ≠ some (.choice l r))
    (fuel pc : Nat) (seen : List Nat) (slots : Slots s) (hpc : pc < code.size)
    (hn : budget code.size s.endPos seen ≤ fuel) (hd : seen.Nodup)
    (hb : ∀ j ∈ seen, j < code.size) :
    ∃ outSeen, ClosureRun code s.endPos (fun i => i ∈ seen) none [(pc, slots)] outSeen
      ((explore code fuel pc s.endPos seen slots).first.map Prod.snd) := by
  induction fuel generalizing pc seen slots with
  | zero => unfold budget at hn; omega
  | succ fuel ih =>
    by_cases hv : pc ∈ seen
    · exact ⟨_, by simpa [explore, hv, Linden.Tree.first] using
          (ClosureRun.skip (pc := pc) (slots := slots) hv (ClosureRun.done _ none) :
            ClosureRun code s.endPos _ _ _ _ _)⟩
    cases hlookup : code[pc]? with
    | none => simp [Nat.not_le.mpr hpc] at hlookup
    | some inst =>
      have htarget := closed pc inst hlookup
      have hd' : (pc :: seen).Nodup := List.nodup_cons.mpr ⟨hv, hd⟩
      have hb' : ∀ j ∈ pc :: seen, j < code.size := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hpc
        · exact hb j hj
      have hlen : (pc :: seen).length ≤ code.size := by
        rw [← List.length_range (n := code.size)]
        exact hd'.length_le_of_subset (fun j hj => List.mem_range.mpr (hb' j hj))
      have bound : budget code.size s.endPos (pc :: seen) ≤ fuel := by
        simp only [budget, List.length_cons] at hn hlen ⊢
        omega
      have tail {next : Nat} {caps : Slots s} (hj : next < code.size) :
          ∃ outSeen, ClosureRun code s.endPos (fun i => i = pc ∨ i ∈ seen) none [(next, caps)] outSeen
            ((explore code fuel next s.endPos (pc :: seen) caps).first.map Prod.snd) := by
        simpa only [List.mem_cons] using ih next (pc :: seen) caps hj bound hd' hb'
      cases inst with
      | accept =>
        refine ⟨fun i => i = pc ∨ i ∈ seen, ClosureRun.visit hv hlookup ?_⟩
        simpa [Control.isAccept, epsilonChildren, explore, hv, hlookup, Linden.Tree.first] using
          (ClosureRun.done (fun i => i = pc ∨ i ∈ seen) (some slots) : ClosureRun code s.endPos _ _ _ _ _)
      | reject =>
        refine ⟨fun i => i = pc ∨ i ∈ seen, ClosureRun.visit hv hlookup ?_⟩
        simp [Control.isAccept, epsilonChildren, explore, hv, hlookup, Linden.Tree.first]
        exact .done _ _
      | jump next =>
        obtain ⟨outSeen, done⟩ := tail (next := next) (caps := slots) htarget
        refine ⟨outSeen, ClosureRun.visit hv hlookup ?_⟩
        simpa [Control.isAccept, epsilonChildren, explore, hv, hlookup] using done
      | choice l r => exact False.elim (noChoice pc l r hlookup)
      | anchor a next =>
        by_cases test : a.test s.endPos
        · obtain ⟨outSeen, done⟩ := tail (next := next) (caps := slots) htarget
          refine ⟨outSeen, ClosureRun.visit hv hlookup ?_⟩
          simpa [Control.isAccept, epsilonChildren, explore, hv, hlookup, test] using done
        · refine ⟨fun i => i = pc ∨ i ∈ seen, ClosureRun.visit hv hlookup ?_⟩
          simp [Control.isAccept, epsilonChildren, explore, hv, hlookup, test, Linden.Tree.first]
          exact .done _ _
      | char c next =>
        refine ⟨fun i => i = pc ∨ i ∈ seen, ClosureRun.visit hv hlookup ?_⟩
        simp [Control.isAccept, epsilonChildren, explore, hv, hlookup, Linden.Tree.first]
        exact .done _ _
      | classes cs next =>
        refine ⟨fun i => i = pc ∨ i ∈ seen, ClosureRun.visit hv hlookup ?_⟩
        simp [Control.isAccept, epsilonChildren, explore, hv, hlookup, Linden.Tree.first]
        exact .done _ _
      | write i next =>
        obtain ⟨outSeen, done⟩ := tail (next := next) (caps := fun j => if j = i then some s.endPos else slots j) htarget
        refine ⟨outSeen, ClosureRun.visit hv hlookup ?_⟩
        simpa [Control.isAccept, epsilonChildren, explore, hv, hlookup] using done

/-- Exact first-leaf equality, including every capture slot, at end of input
for a branch-free compiled term. No claim is made about splits or stepping a
character in this theorem. -/
theorem fixed_captureAnchored_end_eq_first_of_noChoice {s : String} (e : Expr.Fixed.Term)
    (noChoice : ∀ (i l r : Nat), (Expr.Fixed.graph e).code[i]? ≠ some (.choice l r)) :
    (Expr.Fixed.searchTree e s.endPos).first =
      ((Regex.VM.captureAnchored (HistoryStrategy s) (Expr.Fixed.compile e)
        (Expr.Fixed.compile_wf e) s.endPos).map fun h => (s.endPos, historySlots h)) := by
  let nfa := Expr.Fixed.compile e
  let wf := Expr.Fixed.compile_wf e
  let code := (fromNFA nfa).code
  have closed : Closed code := Expr.Fixed.closed_fromNFA wf
  have hpc : nfa.start < code.size := by simpa [code, fromNFA, NFA.size] using wf.start_lt
  have hc : ∀ (i l r : Nat), code[i]? ≠ some (.choice l r) := by
    rw [show code = (Expr.Fixed.graph e).code from congrArg Graph.code (Expr.Fixed.graph_eq_compile e).symm]
    exact noChoice
  let fuel := (Linden.remaining s.endPos + 1) * (code.size + 1)
  have hf : budget code.size s.endPos [] ≤ fuel := by
    simp [fuel, budget, Nat.add_mul, Nat.add_assoc]
  obtain ⟨_, lhs⟩ := explore_end_buildsClosure closed hc fuel nfa.start [] (fun _ => none) hpc hf (by simp) (by simp)
  obtain ⟨_, rhs⟩ := captureAnchored_end_refinesClosure (s := s) nfa wf
  simp only [List.not_mem_nil] at lhs
  have results := (ClosureRun.deterministic lhs rhs).2
  -- Every successful leaf at end of input has endpoint `endPos`.
  have endpoint (n pc : Nat) (seen : List Nat) (slots : Slots s) :
      ∀ res, (explore code n pc s.endPos seen slots).first = some res → res.1 = s.endPos := by
    induction n generalizing pc seen slots with
    | zero => simp [explore, Linden.Tree.first]
    | succ n ih =>
      intro res h
      by_cases hx : pc ∈ seen
      · simp [explore, hx, Linden.Tree.first] at h
      cases atPC : code[pc]? with
      | none => simp [explore, hx, atPC, Linden.Tree.first] at h
      | some inst =>
        cases inst <;> simp only [explore, hx, atPC, ite_false, Linden.Tree.first, ne_eq, not_true_eq_false, dite_false] at h
        case accept => simp [← Option.some.inj h]
        case reject => contradiction
        case jump => exact ih _ _ _ res h
        case choice l r => exact False.elim (hc pc l r atPC)
        case anchor => split at h; exact ih _ _ _ res h; contradiction
        case char => contradiction
        case classes => contradiction
        case write => exact ih _ _ _ res h
  simp only [Expr.Fixed.searchTree, Expr.Fixed.graph_eq_compile]
  change (explore code fuel nfa.start s.endPos [] (fun _ => none)).first = _
  cases he : (explore code fuel nfa.start s.endPos [] (fun _ => none)).first with
  | none =>
    rw [he] at results
    cases hr : Regex.VM.captureAnchored (HistoryStrategy s) nfa wf s.endPos <;> simp_all
  | some res =>
    have hp := endpoint fuel nfa.start [] (fun _ => none) res he
    rw [he] at results
    cases hr : Regex.VM.captureAnchored (HistoryStrategy s) nfa wf s.endPos with
    | none => simp [hr] at results
    | some h =>
      simp [hr] at results
      change some res = some (s.endPos, historySlots h)
      exact congrArg some (Prod.ext hp results)

/-- Keep exactly the controls whose updates the VM retains for the ordered
character step: accepts and consuming instructions. -/
def Control.onFrontier : Control → Bool
  | .accept | .char .. | .classes .. => true
  | _ => false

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

/-- Ordered epsilon-worklist semantics with the consuming frontier and
accept markers retained. -/
inductive ClosureFrameRun {s : String} (code : Array Control) (p : Pos s) :
    (Nat → Prop) → Option (Slots s) → List (Thread s) → List (Thread s) →
    (Nat → Prop) → Option (Slots s) → List (Thread s) → Prop where
  | done (seen : Nat → Prop) (matched : Option (Slots s)) (ready : List (Thread s)) :
    ClosureFrameRun code p seen matched ready [] seen matched ready
  | skip {seen matched ready pc slots rest seen' matched' ready'} (h : seen pc)
      (tail : ClosureFrameRun code p seen matched ready rest seen' matched' ready') :
    ClosureFrameRun code p seen matched ready ((pc, slots) :: rest) seen' matched' ready'
  | visit {seen matched ready pc slots rest seen' matched' ready' inst} (h : ¬seen pc)
      (atPC : code[pc]? = some inst)
      (tail : ClosureFrameRun code p (fun i => i = pc ∨ seen i)
        (if inst.isAccept then matched <|> some slots else matched)
        (ready ++ if inst.onFrontier then [(pc, slots)] else [])
        (epsilonChildren p slots inst ++ rest) seen' matched' ready') :
    ClosureFrameRun code p seen matched ready ((pc, slots) :: rest) seen' matched' ready'

/-- The worklist determines the winning slots and the entire ordered frontier. -/
theorem ClosureFrameRun.deterministic {s : String} {code : Array Control} {p : Pos s}
    {seen matched ready pending end₁ end₂ out₁ out₂ ready₁ ready₂}
    (left : ClosureFrameRun code p seen matched ready pending end₁ out₁ ready₁)
    (right : ClosureFrameRun code p seen matched ready pending end₂ out₂ ready₂) :
    end₁ = end₂ ∧ out₁ = out₂ ∧ ready₁ = ready₂ := by
  induction left generalizing end₂ out₂ ready₂ with
  | done => cases right; exact ⟨rfl, rfl, rfl⟩
  | skip h tail ih =>
    cases right with
    | skip _ r => exact ih r
    | visit hn _ _ => contradiction
  | visit hn atPC tail ih =>
    cases right with
    | skip h _ => contradiction
    | visit _ atPC' r =>
      have same := Option.some.inj (atPC.symm.trans atPC')
      cases same
      exact ih r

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

/-- The graph transition at a consuming control, before epsilon closure. -/
def Control.consumeTarget {s : String} (p : Pos s) (ne : p ≠ s.endPos) : Control → Option Nat
  | .char c k => if p.get ne = c then some k else none
  | .classes cs k => if p.get ne ∈ cs then some k else none
  | _ => none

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

/-- The first successful entry in a frontier, for an arbitrary continuation. -/
def frameFirst {s : String} {α : Type} (k : Thread s → Option α) : List (Thread s) → Option α
  | [] => none
  | t :: ts => k t <|> frameFirst k ts

theorem frameFirst_append {s : String} {α : Type} (k : Thread s → Option α)
    (l r : List (Thread s)) : frameFirst k (l ++ r) = (frameFirst k l <|> frameFirst k r) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.cons_append, frameFirst, ih]
    cases k t <;> rfl

theorem frameFirst_eq_none {s : String} {α : Type} {k : Thread s → Option α}
    {l : List (Thread s)} : frameFirst k l = none ↔ ∀ t ∈ l, k t = none := by
  induction l with
  | nil => simp [frameFirst]
  | cons t l ih =>
    simp only [frameFirst, List.mem_cons, forall_eq_or_imp, ← ih]
    cases k t <;> simp

/-- Evaluate one position using path-local cycle guards. The supplied
continuation interprets accept and consuming controls, not epsilon edges. -/
def epsilonFirst {s : String} {α : Type} (code : Array Control) (p : Pos s)
    (k : Thread s → Option α) : Nat → List Nat → Thread s → Option α
  | 0, _, _ => none
  | fuel + 1, localSeen, t =>
    if t.1 ∈ localSeen then none else
      match code[t.1]? with
      | none => none
      | some inst =>
        if inst.onFrontier then k t else
          frameFirst (epsilonFirst code p k fuel (t.1 :: localSeen)) (epsilonChildren p t.2 inst)

/-- During epsilon DFS, `active` contains the unfinished ancestors. Only
finished states need coverage: their successors were seen and their boundary
threads are represented in `ready`. -/
structure FrontierCoverage {s : String} (code : Array Control) (p : Pos s)
    (active : List Nat) (seen : Nat → Prop) (ready : List (Thread s)) : Prop where
  active_seen : ∀ pc ∈ active, seen pc
  children_seen : ∀ {pc inst} (slots : Slots s), seen pc → pc ∉ active →
    code[pc]? = some inst → ∀ t ∈ epsilonChildren p slots inst, seen t.1
  boundary_ready : ∀ {pc inst}, seen pc → pc ∉ active → code[pc]? = some inst →
    inst.onFrontier = true → ∃ slots, (pc, slots) ∈ ready

/-- If the accumulated frontier has no successful continuation, another
path-local visit to any shared-seen control cannot produce one. Capture
independence is required only for failure, not for the result payload. -/
theorem FrontierCoverage.covered_failure {s : String} {α : Type} {code : Array Control}
    {p : Pos s} {active seen ready} (inv : FrontierCoverage code p active seen ready)
    (k : Thread s → Option α)
    (sameFailure : ∀ pc a b, k (pc, a) = none → k (pc, b) = none)
    (dead : frameFirst k ready = none) (fuel : Nat) {t : Thread s} (ht : seen t.1) :
    epsilonFirst code p k fuel active t = none := by
  induction fuel generalizing active t with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : t.1 ∈ active
    · simp [epsilonFirst, h]
    cases hi : code[t.1]? with
    | none => simp [epsilonFirst, h, hi]
    | some inst =>
      simp only [epsilonFirst, ite_eq_right h, hi]
      split
      next hb =>
        obtain ⟨caps, hm⟩ := inv.boundary_ready ht h hi hb
        exact sameFailure t.1 caps t.2 (frameFirst_eq_none.mp dead _ hm)
      next _ =>
        apply frameFirst_eq_none.mpr
        intro child hc
        have inv' : FrontierCoverage code p (t.1 :: active) seen ready := by
          constructor
          · intro pc hp
            rcases List.mem_cons.mp hp with he | he
            · exact he.symm ▸ ht
            · exact inv.active_seen pc he
          · intro pc inst caps hs ha hi t' hm
            exact inv.children_seen caps hs (fun ha' => ha (List.mem_cons_of_mem _ ha')) hi t' hm
          · intro pc inst hs ha hi hb
            exact inv.boundary_ready hs (fun ha' => ha (List.mem_cons_of_mem _ ha')) hi hb
        exact ih inv' (inv.children_seen t.2 ht h hi child hc)

/-- The same closure traversal with the recursive call on a node's children
separated from the call on its siblings. This exposes the lifetime of a DFS
ancestor without changing the order or the capture states. -/
inductive ClosureBatch {s : String} (code : Array Control) (p : Pos s) :
    (Nat → Prop) → List (Thread s) → List (Thread s) → (Nat → Prop) → List (Thread s) → Prop where
  | done (seen ready) : ClosureBatch code p seen ready [] seen ready
  | skip {seen ready t rest seen' ready'} (hit : seen t.1)
      (tail : ClosureBatch code p seen ready rest seen' ready') :
      ClosureBatch code p seen ready (t :: rest) seen' ready'
  | visit {seen ready t rest inst seen₁ ready₁ seen₂ ready₂} (fresh : ¬seen t.1)
      (atPC : code[t.1]? = some inst)
      (children : ClosureBatch code p (fun pc => pc = t.1 ∨ seen pc)
        (ready ++ if inst.onFrontier then [t] else []) (epsilonChildren p t.2 inst) seen₁ ready₁)
      (siblings : ClosureBatch code p seen₁ ready₁ rest seen₂ ready₂) :
      ClosureBatch code p seen ready (t :: rest) seen₂ ready₂

theorem ClosureBatch.split {s : String} {code : Array Control} {p : Pos s}
    {seen ready l r seen' ready'} (run : ClosureBatch code p seen ready (l ++ r) seen' ready') :
    ∃ mid frame, ClosureBatch code p seen ready l mid frame ∧ ClosureBatch code p mid frame r seen' ready' := by
  induction l generalizing seen ready with
  | nil => exact ⟨seen, ready, .done _ _, run⟩
  | cons head l ih =>
    cases run with
    | skip hit tail =>
      obtain ⟨mid, frame, left, right⟩ := ih tail
      exact ⟨mid, frame, .skip hit left, right⟩
    | visit fresh atPC children siblings =>
      obtain ⟨mid, frame, left, right⟩ := ih siblings
      exact ⟨mid, frame, .visit fresh atPC children left, right⟩

theorem ClosureFrameRun.toBatch {s : String} {code : Array Control} {p : Pos s}
    {seen matched ready pending seen' matched' ready'}
    (run : ClosureFrameRun code p seen matched ready pending seen' matched' ready') :
    ClosureBatch code p seen ready pending seen' ready' := by
  induction run with
  | done => exact .done _ _
  | skip hit _ ih => exact .skip hit ih
  | visit fresh atPC _ ih =>
    obtain ⟨_, _, children, siblings⟩ := ih.split
    exact .visit fresh atPC children siblings

theorem ClosureBatch.seen_mono {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∀ pc, seen pc → seen' pc := by
  induction run with
  | done => exact fun _ h => h
  | skip _ _ ih => exact ih
  | visit _ _ _ _ ih₁ ih₂ => exact fun pc h => ih₂ pc (ih₁ pc (.inr h))

theorem ClosureBatch.pending_seen {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∀ t ∈ pending, seen' t.1 := by
  induction run with
  | done => simp
  | skip hit tail ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact tail.seen_mono _ hit
    · exact ih _ hm
  | visit _ _ children siblings _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact siblings.seen_mono _ (children.seen_mono _ (.inl rfl))
    · exact ih _ hm

theorem ClosureBatch.ready_prefix {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∃ suffix, ready' = ready ++ suffix := by
  induction run with
  | done => exact ⟨[], by simp⟩
  | skip _ _ ih => exact ih
  | @visit _ _ t _ inst _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨suffix₁, h₁⟩ := ih₁
    obtain ⟨suffix₂, h₂⟩ := ih₂
    exact ⟨(if inst.onFrontier then [t] else []) ++ suffix₁ ++ suffix₂, by
      rw [h₂, h₁]; simp only [List.append_assoc]⟩

private theorem FrontierCoverage.push {s : String} {code : Array Control} {p : Pos s}
    {active seen ready} (inv : FrontierCoverage code p active seen ready) (t : Thread s) (inst : Control) :
    FrontierCoverage code p (t.1 :: active) (fun pc => pc = t.1 ∨ seen pc)
      (ready ++ if inst.onFrontier then [t] else []) := by
  constructor
  · intro pc hp
    rcases List.mem_cons.mp hp with h | h
    · exact .inl h
    · exact .inr (inv.active_seen _ h)
  · intro pc op caps hs ha hi child hc
    have hn : pc ≠ t.1 := fun h => ha (List.mem_cons.mpr (.inl h))
    exact .inr (inv.children_seen caps (hs.resolve_left hn) (fun h => ha (List.mem_cons_of_mem _ h)) hi _ hc)
  · intro pc op hs ha hi hb
    have hn : pc ≠ t.1 := fun h => ha (List.mem_cons.mpr (.inl h))
    obtain ⟨caps, hm⟩ := inv.boundary_ready (hs.resolve_left hn) (fun h => ha (List.mem_cons_of_mem _ h)) hi hb
    exact ⟨caps, List.mem_append_left _ hm⟩

private theorem epsilonChildren_pc {s : String} (p : Pos s) (inst : Control) (a b : Slots s)
    {t : Thread s} (hm : t ∈ epsilonChildren p a inst) :
    ∃ u ∈ epsilonChildren p b inst, u.1 = t.1 := by
  cases inst <;> simp_all [epsilonChildren]
  · rcases hm with h | h <;> subst t <;> simp

private theorem FrontierCoverage.pop {s : String} {code : Array Control} {p : Pos s}
    {active ready ready'} {seen seen' : Nat → Prop} {t : Thread s} {inst : Control}
    (atPC : code[t.1]? = some inst)
    (inv : FrontierCoverage code p (t.1 :: active) seen' ready')
    (run : ClosureBatch code p (fun pc => pc = t.1 ∨ seen pc)
      (ready ++ if inst.onFrontier then [t] else []) (epsilonChildren p t.2 inst) seen' ready') :
    FrontierCoverage code p active seen' ready' := by
  constructor
  · exact fun pc h => inv.active_seen pc (List.mem_cons_of_mem _ h)
  · intro pc op caps hs ha hi child hc
    by_cases hp : pc = t.1
    · have he : op = inst := Option.some.inj (hi.symm.trans (hp ▸ atPC))
      subst op
      obtain ⟨u, hu, eq⟩ := epsilonChildren_pc p inst caps t.2 hc
      exact eq ▸ run.pending_seen u hu
    · exact inv.children_seen caps hs (fun h => (List.mem_cons.mp h).elim hp ha) hi child hc
  · intro pc op hs ha hi hb
    by_cases hp : pc = t.1
    · have he : op = inst := Option.some.inj (hi.symm.trans (hp ▸ atPC))
      subst op
      obtain ⟨suffix, h⟩ := run.ready_prefix
      refine ⟨t.2, ?_⟩
      rw [h, ite_eq_left hb]
      apply List.mem_append_left
      apply List.mem_append_right
      simp [hp]
    · exact inv.boundary_ready hs (fun h => (List.mem_cons.mp h).elim hp ha) hi hb

/-- A whole batch appends the same first result as path-local DFS, even
though it prunes against a shared set. The already accumulated frontier is
part of the observation, so a later visit need not agree in isolation. -/
theorem ClosureBatch.preserves_first {s : String} {α : Type} {code : Array Control}
    {p : Pos s} {seen ready pending seen' ready'}
    (run : ClosureBatch code p seen ready pending seen' ready')
    (k : Thread s → Option α)
    (sameFailure : ∀ pc a b, k (pc, a) = none → k (pc, b) = none)
    {active : List Nat} {fuel : Nat} (inv : FrontierCoverage code p active seen ready)
    (distinct : active.Nodup) (bounded : ∀ j ∈ active, j < code.size)
    (budget : code.size + 1 ≤ fuel + active.length) :
    FrontierCoverage code p active seen' ready' ∧
      frameFirst k ready' = (frameFirst k ready <|> frameFirst (epsilonFirst code p k fuel active) pending) := by
  have assoc (a b c : Option α) : ((a <|> b) <|> c) = (a <|> (b <|> c)) := by cases a <;> rfl
  induction run generalizing active fuel with
  | done => exact ⟨inv, by simp [frameFirst]⟩
  | @skip seen ready t rest seen' ready' hit tail ih =>
    obtain ⟨cov, eq⟩ := ih inv distinct bounded budget
    refine ⟨cov, ?_⟩
    rw [eq, frameFirst]
    cases hf : frameFirst k ready with
    | none => rw [inv.covered_failure k sameFailure hf fuel hit]; rfl
    | some a => rfl
  | @visit seen ready t rest inst seen₁ ready₁ seen₂ ready₂ fresh atPC children siblings ih₁ ih₂ =>
    have ha : t.1 ∉ active := fun h => fresh (inv.active_seen _ h)
    have hb : t.1 < code.size := (Array.getElem?_eq_some_iff.mp atPC).choose
    have nd : (t.1 :: active).Nodup := List.nodup_cons.mpr ⟨ha, distinct⟩
    have bd : ∀ j ∈ t.1 :: active, j < code.size := by
      intro j hj
      rcases List.mem_cons.mp hj with h | h
      · exact h ▸ hb
      · exact bounded _ h
    have hlen : (t.1 :: active).length ≤ code.size := by
      rw [← List.length_range (n := code.size)]
      exact nd.length_le_of_subset (fun j hj => List.mem_range.mpr (bd j hj))
    cases fuel with
    | zero => simp at budget hlen; omega
    | succ n =>
      have nb : code.size + 1 ≤ n + (t.1 :: active).length := by simp at *; omega
      obtain ⟨cov₁, eq₁⟩ := ih₁ (inv.push t inst) nd bd nb
      obtain ⟨cov₂, eq₂⟩ := ih₂ (cov₁.pop atPC children) distinct bounded budget
      refine ⟨cov₂, ?_⟩
      rw [eq₂, eq₁, frameFirst_append]
      simp only [frameFirst, epsilonFirst, ite_eq_right ha, atPC, assoc]
      by_cases hf : inst.onFrontier = true
      · have he : epsilonChildren p t.2 inst = [] := by cases inst <;> simp_all [Control.onFrontier, epsilonChildren]
        simp only [ite_eq_left hf, he, frameFirst, assoc]
        cases k t <;> rfl
      · simp only [ite_eq_right hf, frameFirst]
        cases frameFirst k ready <;> rfl

private def endAccept {s : String} (code : Array Control) (t : Thread s) : Option (Pos s × Slots s) :=
  if (code[t.1]?).any Control.isAccept then some (s.endPos, t.2) else none

private theorem ClosureFrameRun.endAccept_eq {s : String} {code : Array Control}
    {p : Pos s} {seen matched ready pending seen' matched' ready'}
    (run : ClosureFrameRun code p seen matched ready pending seen' matched' ready')
    (eq : frameFirst (endAccept code) ready = matched.map fun h => (s.endPos, h)) :
    frameFirst (endAccept code) ready' = matched'.map fun h => (s.endPos, h) := by
  induction run with
  | done => exact eq
  | skip _ _ ih => exact ih eq
  | @visit _ matched _ _ _ _ _ _ _ inst _ atPC _ ih =>
    apply ih
    rw [frameFirst_append, eq]
    cases inst <;> cases matched <;>
      simp [Control.isAccept, Control.onFrontier, frameFirst, endAccept, atPC]

private theorem epsilonFirst_end_eq_explore {s : String} (code : Array Control)
    (fuel : Nat) (seen : List Nat) (t : Thread s) :
    epsilonFirst code s.endPos (endAccept code) fuel seen t =
      (explore code fuel t.1 s.endPos seen t.2).first := by
  induction fuel generalizing seen t with
  | zero => rfl
  | succ n ih =>
    by_cases hv : t.1 ∈ seen
    · simp [epsilonFirst, explore, hv, Linden.Tree.first]
    cases hi : code[t.1]? with
    | none => simp [epsilonFirst, explore, hv, hi, Linden.Tree.first]
    | some inst =>
      cases inst <;> simp [epsilonFirst, explore, hv, hi, Linden.Tree.first, Control.onFrontier,
        epsilonChildren, endAccept, Control.isAccept, frameFirst, ih]
      split <;> simp [frameFirst, ih, Linden.Tree.first]

/-- At EOF, the anchored VM and path-local DFS select the same complete
capture state, with no restrictions on the branches or epsilon cycles. -/
theorem fixed_captureAnchored_end_eq_first {s : String} (e : Expr.Fixed.Term) :
    (Expr.Fixed.searchTree e s.endPos).first =
      ((Regex.VM.captureAnchored (HistoryStrategy s) (Expr.Fixed.compile e)
        (Expr.Fixed.compile_wf e) s.endPos).map fun h => (s.endPos, historySlots h)) := by
  let nfa := Expr.Fixed.compile e
  let wf := Expr.Fixed.compile_wf e
  let init : Regex.VM.SearchState (HistoryStrategy s) nfa := ⟨.empty, Vector.replicate nfa.size []⟩
  let start : εStack (HistoryStrategy s) nfa := [([], ⟨nfa.start, wf.start_lt⟩)]
  have closure := epsilonClosure_projectsFrame nfa wf s.endPos none init start
  dsimp only at closure
  have hinit : seenStates init.states = (fun _ => False) := by
    funext j
    apply propext
    constructor
    · rintro ⟨i, _, hi⟩
      simp [init, Regex.Data.SparseSet.mem, Regex.Data.SparseSet.empty] at hi
    · exact False.elim
  have hframe : readyFrame init = [] := by
    simp [readyFrame, frames, init, Regex.Data.SparseSet.empty]
  rw [hinit, hframe] at closure
  let code := (fromNFA nfa).code
  have inv : FrontierCoverage code s.endPos [] (fun _ => False) [] := by
    constructor <;> simp
  have hfail : ∀ pc (a b : Slots s), endAccept code (pc, a) = none → endAccept code (pc, b) = none := by
    intro pc a b h
    simpa only [endAccept, Prod.fst, Prod.snd, ite_eq_right_iff, reduceCtorEq, imp_false] using h
  have fuel : code.size + 1 ≤ (Linden.remaining s.endPos + 1) * (code.size + 1) + ([] : List Nat).length := by
    simp [Linden.remaining]
  obtain ⟨_, first⟩ := closure.toBatch.preserves_first (endAccept code) hfail inv (by simp) (by simp) fuel
  have accept := closure.endAccept_eq (by rfl)
  have output : Regex.VM.captureAnchored (HistoryStrategy s) nfa wf s.endPos =
      (εClosure (HistoryStrategy s) nfa wf s.endPos none init start).1 := by
    unfold Regex.VM.captureAnchored
    dsimp only
    rw [Regex.VM.captureAnchored.go]
    simp [init, start, Regex.HistoryStrategy.empty_def]
  rw [first] at accept
  simp only [frameFirst, projectStack, start, List.map_cons, List.map_nil, Option.map_map,
    Function.comp_def] at accept
  have same := epsilonFirst_end_eq_explore (s := s) code
    ((Linden.remaining s.endPos + 1) * (code.size + 1)) [] (nfa.start, historySlots ([] : List (Nat × Pos s)))
  change (none <|> epsilonFirst code s.endPos (endAccept code) _ [] (nfa.start, historySlots []) <|> none) = _ at accept
  rw [same] at accept
  unfold Expr.Fixed.searchTree
  rw [Expr.Fixed.graph_eq_compile, output]
  change (explore code ((Linden.remaining s.endPos + 1) * (code.size + 1)) nfa.start s.endPos []
    (historySlots ([] : List (Nat × Pos s)))).first = _
  simpa using accept

end Regex.Data.Expr.Ordered

end
