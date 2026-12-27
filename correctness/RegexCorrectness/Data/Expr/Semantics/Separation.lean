module

import all Regex.Data.Expr
public import Regex.Data.Expr
public import Mathlib.Data.Finset.Basic
public import RegexCorrectness.Data.Expr.Semantics.Captures

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr

def tags : Expr → Finset Nat
| .empty | .epsilon | .anchor _ | .char _ | .classes _ => ∅
| .group tag e => {tag} ∪ e.tags
| .alternate e₁ e₂ => e₁.tags ∪ e₂.tags
| .concat e₁ e₂ => e₁.tags ∪ e₂.tags
| .loop _required _greedy e => e.tags

def Disjoint : Expr → Prop
| .empty | .epsilon | .anchor _ | .char _ | .classes _ => True
| .group tag e => tag ∉ e.tags ∧ e.Disjoint
| .alternate e₁ e₂ => e₁.Disjoint ∧ e₂.Disjoint
| .concat e₁ e₂ => e₁.Disjoint ∧ e₂.Disjoint
| .loop _required _greedy e => e.Disjoint

theorem Captures.mem_tags_of_mem_groups {e : Expr} {s} {p p' : Pos s} {groups} (c : e.Captures p p' groups) :
  ∀ tag first last, (tag, first, last) ∈ groups → tag ∈ e.tags := by
  intro tag first last mem
  induction c with
  | char => simp at mem
  | sparse => simp at mem
  | epsilon => simp at mem
  | anchor h => simp at mem
  | group _ ih =>
    simp at mem
    cases mem with
    | inl eq => simp [eq, tags]
    | inr mem => simp [tags, ih mem]
  | alternateLeft _ ih => simp [tags, ih mem]
  | alternateRight _ ih => simp [tags, ih mem]
  | concat _ _ ih₁ ih₂ =>
    simp at mem
    cases mem with
    | inl mem₁ => simp [tags, ih₁ mem₁]
    | inr mem₂ => simp [tags, ih₂ mem₂]
  | loopEpsilon => simp at mem
  | loopConcat _ _ ih₁ ih₂ =>
    simp at mem
    cases mem with
    | inl mem₁ => simp [tags, ih₁ mem₁]
    | inr mem₂ => exact ih₂ mem₂

end Regex.Data.Expr

end
