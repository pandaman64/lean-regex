module

public import RegexCorrectness.Ordered.Search.BufferProjection
public import RegexCorrectness.Ordered.ExprTree.SearchFacts
public import RegexCorrectness.Spec
import RegexCorrectness.Ordered.ExprTree.Materialize
import all RegexCorrectness.Strategy.Materialize.Basic

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree historySlots)
open Regex.Strategy (EquivMaterializedUpdate materializeRegexGroups slotsBuffer)
open RegexCorrectness.Spec (SearchProblem)

public section

namespace Regex.Data.Expr.Ordered

/-- Project the first ordered Expr match to exactly the requested number of slots. -/
@[expose] def searchBuffer {s : String} (e : Expr) (n : Nat) (p : Pos s) :
    Option (Buffer s n) :=
  (firstAtOrAfter e p).map fun (_, _, writes) => slotsBuffer n (historySlots writes)

/-- A successful buffer comes from the first leaf at the earliest eligible match start. -/
theorem searchBuffer_soundness_leftmost {s : String} {e : Expr} {n : Nat} {p : Pos s}
    {matched : Buffer s n} (disj : e.Disjoint) (h : searchBuffer e n p = some matched) :
    ∃ a b groups, p ≤ a ∧ e.Captures a b groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      ∀ r q other, p ≤ r → e.Captures r q other → a ≤ r := by
  unfold searchBuffer at h
  obtain ⟨⟨a, b, writes⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨le, first⟩ := firstAtOrAfter_some hit
  obtain ⟨groups, cap, project⟩ :=
    materialized_captures_of_mem_leaves disj (Tree.mem_leaves_of_first first)
  refine ⟨a, b, groups, le, cap, fun tag => ⟨fun _ => ?_, fun _ => ?_⟩,
    fun _ _ _ hpr other => firstAtOrAfter_minimal hit hpr other⟩
  · simp only [slotsBuffer, Vector.getElem_ofFn, (project tag).1]
    cases (materializeRegexGroups groups tag).map Prod.fst <;> simp
  · simp only [slotsBuffer, Vector.getElem_ofFn, (project tag).2]
    cases (materializeRegexGroups groups tag).map Prod.snd <;> simp

/-- Every in-bounds slot agrees with the winning capture derivation. -/
theorem searchBuffer_soundness {s : String} {e : Expr} {n : Nat} {p : Pos s}
    {matched : Buffer s n} (disj : e.Disjoint) (h : searchBuffer e n p = some matched) :
    ∃ a b groups, p ≤ a ∧ e.Captures a b groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched := by
  obtain ⟨a, b, groups, le, cap, slots, _⟩ := searchBuffer_soundness_leftmost disj h
  exact ⟨a, b, groups, le, cap, slots⟩

/-- Buffer size does not affect whether a match exists. -/
theorem searchBuffer_none_iff {s : String} {e : Expr} {n : Nat} {p : Pos s} :
    searchBuffer e n p = none ↔ ¬ SearchProblem e p := by
  rw [searchBuffer, Option.map_eq_none_iff, firstAtOrAfter_none_iff]
  rfl

end Regex.Data.Expr.Ordered

end
