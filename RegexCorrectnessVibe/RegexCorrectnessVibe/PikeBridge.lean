module

import all Regex.VM.Basic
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

end Regex.Data.Expr.Ordered

end
