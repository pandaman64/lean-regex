module

public import RegexCorrectnessVibe.ExprTree.Search
public import RegexCorrectnessVibe.ExprTree.Endpoints
import all RegexCorrectnessVibe.ExprTree.Search
import Regex.Data.String

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)

public section

namespace Regex.Data.Expr.Ordered

/-- Search returns the preferred anchored result at the earliest successful start. -/
theorem firstAtOrAfter_some_iff {s : String} {e : Expr} {p a : Pos s} {result : Result s} :
    firstAtOrAfter e p = some (a, result) ↔
      p ≤ a ∧ (tree e a).first = some result ∧
        (∀ r, p ≤ r → r < a → (tree e r).first = none) := by
  rw [firstAtOrAfter]
  cases hp : (tree e p).first with
  | some preferred =>
    constructor
    · intro hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      exact ⟨Pos.le_refl _, hp, fun _ hpr hrp => (Nat.not_lt_of_le hpr hrp).elim⟩
    · rintro ⟨hpa, ha, earlier⟩
      rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
      · have earlier_p := earlier p (Pos.le_refl _) hlt
        simp [hp] at earlier_p
      · rw [hp] at ha
        cases ha
        rfl
  | none =>
    by_cases h : p = s.endPos
    · simp only [dite_eq_left h, reduceCtorEq, false_iff]
      rintro ⟨hpa, ha, _⟩
      have hap : a ≤ p := h ▸ Pos.le_endPos a
      rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
      · exact Nat.not_lt_of_le hap hlt
      · simp [hp] at ha
    · rw [dite_eq_right h, firstAtOrAfter_some_iff (p := p.next h)]
      constructor
      · rintro ⟨hna, ha, earlier⟩
        refine ⟨Pos.le_trans Pos.le_next hna, ha, ?_⟩
        intro r hpr hra
        rcases Pos.lt_or_eq_of_le hpr with hlt | rfl
        · exact earlier r (Pos.next_le_of_lt hlt) hra
        · exact hp
      · rintro ⟨hpa, ha, earlier⟩
        rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
        · exact ⟨Pos.next_le_of_lt hlt, ha, fun r hnr =>
            earlier r (Pos.le_trans Pos.le_next hnr)⟩
        · simp [hp] at ha
termination_by p

/-- A successful search start is not before the requested position. -/
theorem firstAtOrAfter_some {s : String} {e : Expr} {p a : Pos s} {result : Result s}
    (hit : firstAtOrAfter e p = some (a, result)) :
    p ≤ a ∧ (tree e a).first = some result := by
  obtain ⟨le, first, _⟩ := firstAtOrAfter_some_iff.mp hit
  exact ⟨le, first⟩

private theorem no_leaf_of_first_none {α : Type} {t : Tree α} (h : t.first = none)
    {r : α} : r ∉ t.leaves := by
  induction t with
  | fail => simp [Tree.leaves]
  | done => cases h
  | fork l r ihl ihr =>
    cases hl : l.first with
    | none =>
      have hr : r.first = none := by simpa [Tree.first, hl] using h
      simp [Tree.leaves, ihl hl, ihr hr]
    | some x => simp [Tree.first, hl] at h

/-- An anchored Expr search fails exactly when there is no capture derivation. -/
private theorem first_none_iff {s : String} {e : Expr} {p : Pos s} :
    (tree e p).first = none ↔ ¬ ∃ q groups, e.Captures p q groups := by
  constructor
  · rintro miss ⟨q, groups, cap⟩
    obtain ⟨writes, leaf⟩ := exists_leaf_iff_captures.mpr ⟨groups, cap⟩
    exact no_leaf_of_first_none miss leaf
  · intro miss
    cases hit : (tree e p).first with
    | none => rfl
    | some result =>
      obtain ⟨q, writes⟩ := result
      obtain ⟨groups, cap⟩ := exists_leaf_iff_captures.mp ⟨writes, Tree.mem_leaves_of_first hit⟩
      exact (miss ⟨q, groups, cap⟩).elim

/-- No capture derivation can start before the winner and at or after the requested start. -/
theorem firstAtOrAfter_minimal {s : String} {e : Expr} {p a r q : Pos s} {result : Result s}
    {groups : CaptureGroups s} (hit : firstAtOrAfter e p = some (a, result))
    (le : p ≤ r) (cap : e.Captures r q groups) : a ≤ r := by
  apply Nat.le_of_not_gt
  intro earlier
  exact first_none_iff.mp ((firstAtOrAfter_some_iff.mp hit).2.2 r le earlier) ⟨q, groups, cap⟩

/-- Unanchored search fails exactly when there is no capture derivation at any eligible start. -/
theorem firstAtOrAfter_none_iff {s : String} {e : Expr} {p : Pos s} :
    firstAtOrAfter e p = none ↔ ¬ ∃ a b groups, p ≤ a ∧ e.Captures a b groups := by
  constructor
  · rw [firstAtOrAfter]
    cases hp : (tree e p).first with
    | some result => simp
    | none =>
      by_cases h : p = s.endPos
      · rintro _ ⟨a, b, groups, hpa, cap⟩
        have hap : a ≤ p := h ▸ Pos.le_endPos a
        rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
        · exact Nat.not_lt_of_le hap hlt
        · exact first_none_iff.mp hp ⟨b, groups, cap⟩
      · rw [dite_eq_right h, firstAtOrAfter_none_iff (p := p.next h)]
        rintro later ⟨a, b, groups, hpa, cap⟩
        rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
        · exact later ⟨a, b, groups, Pos.next_le_of_lt hlt, cap⟩
        · exact first_none_iff.mp hp ⟨b, groups, cap⟩
  · intro miss
    cases hit : firstAtOrAfter e p with
    | none => rfl
    | some result =>
      obtain ⟨a, b, writes⟩ := result
      obtain ⟨le, first⟩ := firstAtOrAfter_some hit
      obtain ⟨groups, cap⟩ := exists_leaf_iff_captures.mp ⟨writes, Tree.mem_leaves_of_first first⟩
      exact (miss ⟨a, b, groups, le, cap⟩).elim
termination_by p

end Regex.Data.Expr.Ordered

end
