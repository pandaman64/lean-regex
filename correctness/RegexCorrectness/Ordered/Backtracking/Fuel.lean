module

public import RegexCorrectness.Ordered.Backtracking.Basic

open String (Pos)

@[expose]
public section

namespace Regex.NFA.Semantics.Backtracking

theorem bytes_next_lt {s : String} {p : Pos s} (h : p ≠ s.endPos) :
    remaining (p.next h) < remaining p := by
  have h₁ : p.offset.byteIdx < (p.next h).offset.byteIdx := by
    simpa [Pos.lt_iff, Pos.Raw.lt_iff] using (Pos.lt_next (h := h))
  have h₂ := Pos.byteIdx_offset_le_utf8ByteSize (p := p.next h)
  unfold remaining
  omega

/-- A fresh in-bounds control extends the local history and strictly reduces the budget. -/
theorem budget_cons {s : String} (p : Pos s) {size pc : Nat} {seen : List Nat}
    (fresh : pc ∉ seen) (hpc : pc < size) (nodup : seen.Nodup) (bounds : ∀ j ∈ seen, j < size) :
    (pc :: seen).Nodup ∧ (∀ j ∈ pc :: seen, j < size) ∧
      budget size p (pc :: seen) < budget size p seen := by
  have nd := List.nodup_cons.mpr ⟨fresh, nodup⟩
  have bd : ∀ j ∈ pc :: seen, j < size := by simpa using And.intro hpc bounds
  refine ⟨nd, bd, ?_⟩
  have len : (pc :: seen).length ≤ size := by
    rw [← List.length_range (n := size)]
    exact nd.length_le_of_subset fun j hj => List.mem_range.mpr (bd j hj)
  simp only [budget, List.length_cons] at len ⊢
  omega

/-- Consuming input lowers the budget even when the local history is reset. -/
theorem budget_next {s : String} {p : Pos s} (size : Nat) (seen : List Nat) (h : p ≠ s.endPos) :
    budget size (p.next h) [] < budget size p seen := by
  have hmul := Nat.mul_le_mul_right (size + 1) (bytes_next_lt h)
  rw [Nat.succ_mul] at hmul
  simp only [budget, List.length_nil, Nat.sub_zero]
  omega

/-- Once sufficiently fuelled, the ordered tree does not depend on the fuel.
The invariant tracks both remaining input bytes and unvisited local controls. -/
theorem explore_stable {s : String} {code : Array NFA.Node} {n m pc : Nat} {p : Pos s}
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
        obtain ⟨hd', hb', shrink⟩ := budget_cons p hp hpc hd hb
        have stay {next : Nat} {caps : Slots s} :
            explore code n next p (pc :: seen) caps = explore code m next p (pc :: seen) caps :=
          ih (by omega) (by omega) hd' hb'
        have advance (h : p ≠ s.endPos) {next : Nat} :
            explore code n next (p.next h) [] slots = explore code m next (p.next h) [] slots := by
          have hbudget := budget_next code.size seen h
          exact ih (by omega) (by omega) (by simp) (by simp)
        cases instruction <;> simp only [explore, hp, hc, ite_false]
        · exact stay
        · split <;> first | exact stay | rfl
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl
        · rw [stay, stay]
        · exact stay
        · split
          next h => split <;> first | exact advance h | rfl
          next => rfl

end Regex.NFA.Semantics.Backtracking

end
