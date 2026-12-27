module

public import RegexCorrectnessVibe.FixedProof

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

def budget {s : String} (size : Nat) (p : Pos s) (seen : List Nat) : Nat :=
  Linden.remaining p * (size + 1) + (size - seen.length) + 1

private theorem bytes_next_lt {s : String} {p : Pos s} (h : p ≠ s.endPos) :
    Linden.remaining (p.next h) < Linden.remaining p := by
  have h₁ : p.offset.byteIdx < (p.next h).offset.byteIdx := by
    simpa [Pos.lt_iff, Pos.Raw.lt_iff] using (Pos.lt_next (h := h))
  have h₂ := Pos.byteIdx_offset_le_utf8ByteSize (p := p.next h)
  unfold Linden.remaining
  omega

/-- Once sufficiently fuelled, the ordered tree does not depend on the fuel.
The invariant tracks both remaining input bytes and unvisited local controls. -/
theorem explore_stable {s : String} {code : Array Control} {n m pc : Nat} {p : Pos s}
    {seen : List Nat} {slots : Slots s} (hn : budget code.size p seen ≤ n)
    (hm : budget code.size p seen ≤ m) (hd : seen.Nodup)
    (hb : ∀ j ∈ seen, j < code.size) :
    explore code n pc p seen slots = explore code m pc p seen slots := by
  induction n generalizing m pc p seen slots with
  | zero => unfold budget at hn; omega
  | succ n ih =>
    cases m with
    | zero => unfold budget at hm; omega
    | succ m =>
      by_cases hp : pc ∈ seen
      · simp [explore, hp]
      cases hc : code[pc]? with
      | none => simp [explore, hp, hc]
      | some instruction =>
        have hpc := (Array.getElem?_eq_some_iff.mp hc).choose
        have hd' : (pc :: seen).Nodup := List.nodup_cons.mpr ⟨hp, hd⟩
        have hb' : ∀ j ∈ pc :: seen, j < code.size := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hpc
          · exact hb j hj
        have hlen : (pc :: seen).length ≤ code.size := by
          rw [← List.length_range (n := code.size)]
          exact hd'.length_le_of_subset (fun j hj => List.mem_range.mpr (hb' j hj))
        have shrink : budget code.size p (pc :: seen) < budget code.size p seen := by
          simp only [budget, List.length_cons] at hlen ⊢
          omega
        have stay {next : Nat} {caps : Slots s} :
            explore code n next p (pc :: seen) caps = explore code m next p (pc :: seen) caps :=
          ih (by omega) (by omega) hd' hb'
        have advance (h : p ≠ s.endPos) {next : Nat} :
            explore code n next (p.next h) [] slots = explore code m next (p.next h) [] slots := by
          have hlt := bytes_next_lt h
          have hmul := Nat.mul_le_mul_right (code.size + 1) (show Linden.remaining (p.next h) + 1 ≤ Linden.remaining p by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hbudget : budget code.size (p.next h) [] < budget code.size p seen := by
            simp only [budget, List.length_nil, Nat.sub_zero]
            omega
          exact ih (by omega) (by omega) (by simp) (by simp)
        cases instruction <;> simp only [explore, hp, hc, ite_false]
        · exact stay
        · rw [stay, stay]
        · split <;> first | exact stay | rfl
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl
        · exact stay

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Ordered

/-- Outgoing edges in a closed prefix never target the appended wrappers. -/
def Control.bounded (size : Nat) : Control → Prop
  | .accept | .reject => True
  | .jump n | .anchor _ n | .char _ n | .classes _ n | .write _ n => n < size
  | .choice l r => l < size ∧ r < size

def Closed (code : Array Control) : Prop :=
  ∀ (i : Nat) (instruction : Control), code[i]? = some instruction → instruction.bounded code.size

/-- A closed prefix cannot reach the appended entry controls, so their visited
bits are irrelevant. Consuming a character resets both visit lists. -/
theorem explore_closed_prefix {s : String} {code extended : Array Control}
    (closed : Closed code) (prefixEq : ∀ i, i < code.size → extended[i]? = code[i]?)
    (fuel pc : Nat) (p : Pos s) (seen₁ seen₂ : List Nat) (slots : Slots s)
    (hpc : pc < code.size) (hseen : ∀ i, i < code.size → (i ∈ seen₁ ↔ i ∈ seen₂)) :
    explore extended fuel pc p seen₁ slots = explore code fuel pc p seen₂ slots := by
  induction fuel generalizing pc p seen₁ seen₂ slots with
  | zero => rfl
  | succ n ih =>
    by_cases hv : pc ∈ seen₁
    · have hv' := (hseen pc hpc).mp hv
      simp [explore, hv, hv']
    · have hv' : pc ∉ seen₂ := fun h => hv ((hseen pc hpc).mpr h)
      have hc' := prefixEq pc hpc
      simp only [explore, hv, hv', ite_false, hc']
      cases hc : code[pc]? with
      | none => rfl
      | some node =>
        have hb := closed pc node hc
        have stay {at' : Nat} {caps : Slots s} (ha : at' < code.size) :
            explore extended n at' p (pc :: seen₁) caps = explore code n at' p (pc :: seen₂) caps :=
          ih at' p _ _ caps ha (by intro i hi; simp [List.mem_cons, hseen i hi])
        have step (h : p ≠ s.endPos) {at' : Nat} (ha : at' < code.size) :
            explore extended n at' (p.next h) [] slots = explore code n at' (p.next h) [] slots :=
          ih at' (p.next h) [] [] slots ha (by simp)
        cases node <;> simp only [Control.bounded] at hb <;> dsimp only
        · exact stay hb
        · rw [stay hb.1, stay hb.2]
        · split <;> first | exact stay hb | rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · split
          next h => split <;> first | exact step h hb | rfl
          next => rfl
        · exact stay hb

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Fixed

open Ordered

private def core (e : Term) : Graph :=
  let body := lower #[.accept, .reject] 1 e
  { body with code := body.code.setIfInBounds 1 (.choice body.entry 0) }

private theorem closed_fromNFA {nfa : Regex.NFA} (wf : nfa.WellFormed) :
    Closed (fromNFA nfa).code := by
  intro i node h
  have hget : (nfa.nodes.map fromNode)[i]? = some node := h
  rw [Array.getElem?_map] at hget
  cases eq : nfa.nodes[i]? with
  | none => simp [eq] at hget
  | some ins =>
    have hn := Array.getElem?_eq_some_iff.mp eq
    have hb := wf.inBounds' i hn.choose hn.choose_spec
    simp [eq] at hget
    subst node
    cases ins <;> simp_all [Control.bounded, fromNFA, fromNode, Regex.NFA.Node.inBounds, Regex.NFA.size]

private theorem core_bounds (e : Term) :
    Closed (core e).code ∧ (core e).entry < (core e).code.size ∧ 0 < (core e).code.size := by
  let base : Regex.NFA := ⟨#[.done, .fail]⟩
  let body := pushFixed base 1 e
  have hw : body.WellFormed := pushFixed_wf e base 1 (by decide) (by decide)
  let patched : Regex.NFA := ⟨body.nodes.setIfInBounds 1 (.split body.start 0)⟩
  have hp : patched.WellFormed := patch_wf body hw 1 _
    (Regex.NFA.Node.inBounds.split_iff.mpr ⟨hw.start_lt, hw.size_lt⟩)
  have eq : core e = fromNFA patched := by
    have ht := lower_eq_compile e base 1
    have ht' : lower #[.accept, .reject] 1 e = fromNFA body := by
      simpa [base, body, fromNode] using ht
    unfold core
    rw [ht']
    simp [patched, fromNFA, fromNode, Regex.NFA.start, Regex.NFA.size]
  rw [eq]
  refine ⟨closed_fromNFA hp, ?_, ?_⟩
  · simpa [fromNFA, Regex.NFA.size] using hp.start_lt
  · simpa [fromNFA, Regex.NFA.size] using hp.size_lt

private theorem greedy_star_graph (e : Term) :
    graph (.loop false true e) = emit (core e).code (.choice (core e).entry 0) := by
  simp [graph, lower, core, emit, choose]

private theorem greedy_optional_graph (e : Term) :
    graph (optional true (.loop true true e)) =
      emit (((core e).code.push (.jump (core e).entry)).push (.jump 0))
        (.choice (core e).code.size ((core e).code.size + 1)) := by
  simp [graph, optional, lower, Ordered.lower, core, emit, choose]

/-- Greedy star and optional greedy plus have exactly the same ordered tree,
including failing branches, UTF-8 endpoints, and all capture slots. -/
theorem greedy_star_tree_eq_optional_plus {s : String} (e : Term) (p : Pos s) :
    searchTree (.loop false true e) p = searchTree (optional true (.loop true true e)) p := by
  obtain ⟨hc, he, hz⟩ := core_bounds e
  let c := (core e).code
  let entry := (core e).entry
  let a := c.push (.choice entry 0)
  let b := ((c.push (.jump entry)).push (.jump 0)).push (.choice c.size (c.size + 1))
  let n := (Linden.remaining p + 1) * (c.size + 2) - 1
  let m := (Linden.remaining p + 1) * (c.size + 4) - 2
  have hn : budget c.size p [] ≤ n := by
    dsimp [n]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hm : budget c.size p [] ≤ m := by
    dsimp [m]
    simp only [budget, List.length_nil, Nat.sub_zero, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have na : (Linden.remaining p + 1) * (a.size + 1) = n + 1 := by
    simp only [a, Array.size_push, n, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have mb : (Linden.remaining p + 1) * (b.size + 1) = m + 1 + 1 := by
    simp only [b, Array.size_push, m, Nat.add_assoc, Nat.reduceAdd, Nat.add_mul, Nat.one_mul]
    omega
  have ha (i : Nat) (hi : i < c.size) : a[i]? = c[i]? := by
    simp only [a, Array.getElem?_push, ite_eq_right (show i ≠ c.size by omega)]
  have hb (i : Nat) (hi : i < c.size) : b[i]? = c[i]? := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show i ≠ c.size + 1 + 1 by omega),
      ite_eq_right (show i ≠ c.size + 1 by omega), ite_eq_right (show i ≠ c.size by omega)]
  have astep (i : Nat) (hi : i < c.size) :
      explore a n i p [c.size] (fun _ => none) = explore c n i p [] (fun _ => none) :=
    explore_closed_prefix hc ha _ _ _ _ _ _ hi (by intro j hj; change j < c.size at hj; simp [show j ≠ c.size by omega])
  have bstep (i : Nat) (hi : i < c.size) (j : Nat) (hj : c.size ≤ j) :
      explore b m i p [j, c.size + 2] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_closed_prefix hc hb _ _ _ _ _ _ hi (by intro k hk; change k < c.size at hk; simp [show k ≠ j by omega, show k ≠ c.size + 2 by omega])
  have stable (i : Nat) :
      explore c n i p [] (fun _ => none) = explore c m i p [] (fun _ => none) :=
    explore_stable hn hm (by simp) (by simp)
  simp only [searchTree, greedy_star_graph, greedy_optional_graph, emit]
  change explore a ((Linden.remaining p + 1) * (a.size + 1)) c.size p [] (fun _ => none) =
    explore b ((Linden.remaining p + 1) * (b.size + 1)) ((c.push (.jump entry)).push (.jump 0)).size p [] (fun _ => none)
  rw [na, mb]
  rw [show ((c.push (.jump entry)).push (.jump 0)).size = c.size + 2 by simp]
  have aroot : a[c.size]? = some (.choice entry 0) := by simp [a]
  have broot : b[c.size + 2]? = some (.choice c.size (c.size + 1)) := by
    simp only [b, Array.getElem?_push, Array.size_push, Nat.add_assoc, Nat.reduceAdd, ite_true]
  have bleft : b[c.size]? = some (.jump entry) := by
    simp only [b, Array.getElem?_push, Array.size_push, ite_eq_right (show c.size ≠ c.size + 1 + 1 by omega),
      ite_eq_right (show c.size ≠ c.size + 1 by omega), ite_true]
  have bright : b[c.size + 1]? = some (.jump 0) := by
    simp only [b, Array.getElem?_push, Array.size_push,
      ite_eq_right (show c.size + 1 ≠ c.size + 1 + 1 by omega), ite_true]
  have h₁ : c.size ≠ c.size + 2 := by omega
  have h₂ : c.size + 1 ≠ c.size + 2 := by omega
  simp only [explore, List.not_mem_nil, h₁, h₂, List.mem_singleton, ite_false, aroot, broot, bleft, bright]
  rw [astep _ he, astep _ hz, bstep _ he _ (by omega), bstep _ hz _ (by omega), stable entry, stable 0]

end Regex.Data.Expr.Fixed

end
