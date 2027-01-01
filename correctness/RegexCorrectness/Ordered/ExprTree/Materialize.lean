module

public import RegexCorrectness.Ordered.ExprTree.Captures
import all RegexCorrectness.Ordered.ExprTree.Captures
public import RegexCorrectness.Ordered.Backtracking.Slots
public import RegexCorrectness.Data.Expr.Semantics.Separation
public import RegexCorrectness.Strategy.Materialize.Basic
import all RegexCorrectness.Strategy.Materialize.Basic
import Mathlib.Data.List.Basic

open String (Pos)
open Regex.NFA.Semantics.Backtracking (historySlots historySlots_snoc)
open Regex.Strategy (materializeRegexGroups)

public section

namespace Regex.Data.Expr.Ordered

private theorem replay_append {s : String} (a b : List (Nat × Pos s)) (i : Nat) :
    historySlots (a ++ b) i = (historySlots b i <|> historySlots a i) := by
  induction b using List.reverseRecOn with
  | nil => simp [historySlots]
  | append_singleton b next ih =>
    obtain ⟨slot, p⟩ := next
    rw [← List.append_assoc]
    simp only [historySlots_snoc]
    split <;> simp [ih]

private theorem group_present {s : String} {g : CaptureGroups s} {tag : Nat} {span : Pos s × Pos s}
    (h : materializeRegexGroups g tag = some span) : (tag, span.1, span.2) ∈ g := by
  induction g with
  | empty => cases h
  | group id p q inner ih =>
    by_cases htag : id = tag
    · subst id
      simp [materializeRegexGroups] at h
      simp [← h]
    · have hi : materializeRegexGroups inner tag = some span := by
        simpa [materializeRegexGroups, htag] using h
      exact CaptureGroups.mem_group.mpr (Or.inr (ih hi))
  | concat l r ihl ihr =>
    cases hr : materializeRegexGroups r tag with
    | none => exact CaptureGroups.mem_concat.mpr (Or.inl (ihl (by simpa [materializeRegexGroups, hr] using h)))
    | some p => exact CaptureGroups.mem_concat.mpr (Or.inr (ihr (by simpa [materializeRegexGroups, hr] using h)))

private theorem replay_concat {s : String} {l r : CaptureGroups s} {tag : Nat}
    (hl : historySlots l.writes (2 * tag) = (materializeRegexGroups l tag).map Prod.fst ∧
      historySlots l.writes (2 * tag + 1) = (materializeRegexGroups l tag).map Prod.snd)
    (hr : historySlots r.writes (2 * tag) = (materializeRegexGroups r tag).map Prod.fst ∧
      historySlots r.writes (2 * tag + 1) = (materializeRegexGroups r tag).map Prod.snd) :
    historySlots (CaptureGroups.concat l r).writes (2 * tag) =
      (materializeRegexGroups (.concat l r) tag).map Prod.fst ∧
    historySlots (CaptureGroups.concat l r).writes (2 * tag + 1) =
      (materializeRegexGroups (.concat l r) tag).map Prod.snd := by
  simp only [CaptureGroups.writes, replay_append, hl.1, hl.2, hr.1, hr.2, materializeRegexGroups]
  cases materializeRegexGroups r tag <;> simp

/-- For disjoint nested groups, replaying the raw writes agrees with the
existing last-group materialization. Across iterations, later writes win. -/
theorem captures_writes_materialize {s : String} {e : Expr} {p q : Pos s} {g : CaptureGroups s}
    (cap : e.Captures p q g) (disj : e.Disjoint) (tag : Nat) :
    historySlots g.writes (2 * tag) = (materializeRegexGroups g tag).map Prod.fst ∧
    historySlots g.writes (2 * tag + 1) = (materializeRegexGroups g tag).map Prod.snd := by
  induction cap with
  | char | sparse | epsilon | anchor | loopEpsilon => exact ⟨rfl, rfl⟩
  | alternateLeft _ ih => exact ih disj.1
  | alternateRight _ ih => exact ih disj.2
  | concat _ _ l r => exact replay_concat (l disj.1) (r disj.2)
  | loopConcat _ _ l r => exact replay_concat (l disj) (r disj)
  | @group p q g id body inner ih =>
    have ⟨lo, hi⟩ := ih disj.2
    change historySlots (([(2 * id, p)] ++ g.writes) ++ [(2 * id + 1, q)]) (2 * tag) = _ ∧
      historySlots (([(2 * id, p)] ++ g.writes) ++ [(2 * id + 1, q)]) (2 * tag + 1) = _
    simp only [replay_append, lo, hi, materializeRegexGroups]
    by_cases eq : id = tag
    · subst id
      have absent : materializeRegexGroups g tag = none := by
        cases hg : materializeRegexGroups g tag with
        | none => rfl
        | some span => exact (disj.1 (inner.mem_tags_of_mem_groups _ _ _ (group_present hg))).elim
      simp [absent, historySlots]
    · have h₁ : 2 * tag ≠ 2 * id := by omega
      have h₂ : 2 * tag ≠ 2 * id + 1 := by omega
      have h₃ : 2 * tag + 1 ≠ 2 * id := by omega
      simp [eq, h₁, h₂, h₃, historySlots]

/-- Each successful leaf agrees with the older materialized capture result
when nested groups do not reuse a tag. -/
theorem materialized_captures_of_mem_leaves {s : String} {e : Expr} {p q : Pos s}
    {writes : List (Nat × Pos s)} (disj : e.Disjoint) (hit : (q, writes) ∈ (tree e p).leaves) :
    ∃ g, e.Captures p q g ∧ ∀ tag,
      historySlots writes (2 * tag) = (materializeRegexGroups g tag).map Prod.fst ∧
      historySlots writes (2 * tag + 1) = (materializeRegexGroups g tag).map Prod.snd := by
  obtain ⟨g, cap, eq⟩ := captures_of_mem_leaves hit
  exact ⟨g, cap, eq ▸ captures_writes_materialize cap disj⟩

/-- The outer group of a search expression records the endpoints of each leaf. -/
theorem group_zero_of_mem_leaves {s : String} {e : Expr} {p q : Pos s}
    {writes : List (Nat × Pos s)} (disj : (Expr.group 0 e).Disjoint)
    (hit : (q, writes) ∈ (tree (.group 0 e) p).leaves) :
    p ≤ q ∧ historySlots writes 0 = some p ∧ historySlots writes 1 = some q := by
  obtain ⟨_, cap, project⟩ := materialized_captures_of_mem_leaves disj hit
  refine ⟨cap.le, ?_⟩
  cases cap
  simpa [materializeRegexGroups] using project 0

end Regex.Data.Expr.Ordered

end
