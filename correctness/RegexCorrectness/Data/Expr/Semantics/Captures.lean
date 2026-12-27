module

import all Regex.Data.Expr
public import Regex.Data.Expr
public import RegexCorrectness.Data.Expr.Semantics.CaptureGroups
import RegexCorrectness.Data.String

open String (Pos)

public section

namespace Regex.Data

inductive Expr.Captures {s : String} : Pos s → Pos s → CaptureGroups s → Expr → Prop where
  | char {p c} (ne : p ≠ s.endPos) (eq : p.get ne = c) : Expr.Captures p (p.next ne) .empty (.char c)
  | sparse {p cs} (ne : p ≠ s.endPos) (h : p.get ne ∈ cs) : Expr.Captures p (p.next ne) .empty (.classes cs)
  | epsilon {p} : Expr.Captures p p .empty .epsilon
  | anchor {p anchor} (h : anchor.test p) : Expr.Captures p p .empty (.anchor anchor)
  | group {p p' groups tag e} (cap : Expr.Captures p p' groups e) :
    Expr.Captures p p' (.group tag p p' groups) (.group tag e)
  | alternateLeft {p p' groups e₁ e₂} (cap : Expr.Captures p p' groups e₁) :
    Expr.Captures p p' groups (.alternate e₁ e₂)
  | alternateRight {p p' groups e₁ e₂} (cap : Expr.Captures p p' groups e₂) :
    Expr.Captures p p' groups (.alternate e₁ e₂)
  | concat {p p' p'' groups₁ groups₂ e₁ e₂} (cap₁ : Expr.Captures p p' groups₁ e₁) (cap₂ : Expr.Captures p' p'' groups₂ e₂) :
    Expr.Captures p p'' (.concat groups₁ groups₂) (.concat e₁ e₂)
  | loopEpsilon {p greedy e} : Expr.Captures p p .empty (.loop false greedy e)
  | loopConcat {p p' p'' groups₁ groups₂ required greedy e}
    (cap₁ : Expr.Captures p p' groups₁ e) (cap₂ : Expr.Captures p' p'' groups₂ (.loop false greedy e)) :
    Expr.Captures p p'' (.concat groups₁ groups₂) (.loop required greedy e)

namespace Expr.Captures

theorem le {s} {p p' : Pos s} {groups e} (c : Expr.Captures p p' groups e) : p ≤ p' := by
  induction c with
  | char vf => exact Pos.le_of_lt Pos.lt_next
  | sparse vf => exact Pos.le_of_lt Pos.lt_next
  | epsilon => exact Nat.le_refl _
  | anchor => exact Nat.le_refl _
  | group _ ih => exact ih
  | alternateLeft _ ih => exact ih
  | alternateRight _ ih => exact ih
  | concat _ _ ih₁ ih₂ => exact Nat.le_trans ih₁ ih₂
  | loopEpsilon => exact Nat.le_refl _
  | loopConcat _ _ ih₁ ih₂ => exact Nat.le_trans ih₁ ih₂

end Expr.Captures

end Regex.Data

end
