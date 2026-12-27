module

public import RegexCorrectnessVibe.Ordered

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

def budget {s : String} (size : Nat) (p : Pos s) (seen : List Nat) : Nat :=
  Linden.remaining p * (size + 1) + (size - seen.length) + 1

theorem bytes_next_lt {s : String} {p : Pos s} (h : p ≠ s.endPos) :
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

end