module

public import RegexCorrectnessVibe.OrderedFuel
import Regex.Data.String

open Regex (NFA)
open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

/-- The first ordered DFS result from one start, with no captures initially set. -/
def anchoredFirst {s : String} (code : Array NFA.Node) (entry : Nat) (p : Pos s) :
    Option (Pos s × Slots s) :=
  (explore code (budget code.size p []) entry p [] (fun _ => none)).first

theorem tree_first_eq_anchoredFirst {s : String} (e : Expr) (p : Pos s) :
    (tree e p).first = anchoredFirst (NFA.compile e).nodes (NFA.compile e).start p := rfl

/-- Try each valid start in input order, including EOF. At the first successful
start, keep the endpoint and captures of its preferred anchored path. -/
def firstAtOrAfter {s : String} (code : Array NFA.Node) (entry : Nat) (p : Pos s) :
    Option (Pos s × (Pos s × Slots s)) :=
  match anchoredFirst code entry p with
  | some result => some (p, result)
  | none => if h : p = s.endPos then none else firstAtOrAfter code entry (p.next h)
termination_by p

/-- One step of the unanchored search. -/
theorem firstAtOrAfter_eq {s : String} (code : Array NFA.Node) (entry : Nat) (p : Pos s) :
    firstAtOrAfter code entry p =
      match anchoredFirst code entry p with
      | some result => some (p, result)
      | none => if h : p = s.endPos then none else firstAtOrAfter code entry (p.next h) := by
  rw [firstAtOrAfter]

/-- The reported start is the least successful start at or after `p`, and its
endpoint and slots are exactly those of the anchored DFS result at that start. -/
theorem firstAtOrAfter_some_iff {s : String} {code : Array NFA.Node} {entry : Nat}
    {p a : Pos s} {result : Pos s × Slots s} :
    firstAtOrAfter code entry p = some (a, result) ↔
      p ≤ a ∧ anchoredFirst code entry a = some result ∧
        (∀ r, p ≤ r → r < a → anchoredFirst code entry r = none) := by
  rw [firstAtOrAfter_eq]
  cases hp : anchoredFirst code entry p with
  | some preferred =>
    constructor
    · intro he
      rcases Prod.mk.inj (Option.some.inj he) with ⟨ha, hr⟩
      subst a
      subst result
      exact ⟨Nat.le_refl _, hp, fun _ hpr hrp => (Nat.not_lt_of_le hpr hrp).elim⟩
    · rintro ⟨hpa, ha, hleast⟩
      rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
      · have := hleast p (Nat.le_refl _) hlt
        simp [hp] at this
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
      · rintro ⟨hna, ha, hleast⟩
        refine ⟨Pos.le_trans Pos.le_next hna, ha, ?_⟩
        intro r hpr hra
        rcases Pos.lt_or_eq_of_le hpr with hlt | rfl
        · exact hleast r (Pos.next_le_of_lt hlt) hra
        · exact hp
      · rintro ⟨hpa, ha, hleast⟩
        rcases Pos.lt_or_eq_of_le hpa with hlt | rfl
        · exact ⟨Pos.next_le_of_lt hlt, ha, fun r hnr =>
            hleast r (Pos.le_trans Pos.le_next hnr)⟩
        · simp [hp] at ha
termination_by p

/-- Failure means no start at or after `p` has an anchored DFS result. -/
theorem firstAtOrAfter_none_iff {s : String} {code : Array NFA.Node} {entry : Nat}
    {p : Pos s} :
    firstAtOrAfter code entry p = none ↔ ∀ r, p ≤ r → anchoredFirst code entry r = none := by
  constructor
  · rw [firstAtOrAfter_eq]
    cases hp : anchoredFirst code entry p with
    | some preferred => simp
    | none =>
      by_cases h : p = s.endPos
      · intro _ r hpr
        have hrp : r ≤ p := h ▸ Pos.le_endPos r
        rcases Pos.lt_or_eq_of_le hpr with hlt | rfl
        · exact (Nat.not_lt_of_le hrp hlt).elim
        · exact hp
      · rw [dite_eq_right h, firstAtOrAfter_none_iff (p := p.next h)]
        intro hnone r hpr
        rcases Pos.lt_or_eq_of_le hpr with hlt | rfl
        · exact hnone r (Pos.next_le_of_lt hlt)
        · exact hp
  · intro hnone
    cases h : firstAtOrAfter code entry p with
    | none => rfl
    | some hit =>
      obtain ⟨hle, ha, _⟩ := firstAtOrAfter_some_iff.mp h
      rw [hnone _ hle] at ha
      contradiction
termination_by p

end Regex.Data.Expr.Ordered

end
