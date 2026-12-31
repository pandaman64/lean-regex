module

public import RegexCorrectnessVibe.Search.Capture
public import RegexCorrectnessVibe.ExprTree.SearchFacts
public import RegexCorrectness.Spec
import RegexCorrectnessVibe.ExprTree.Materialize
import all Regex.Regex.Basic
import all RegexCorrectness.Regex.Basic
import all RegexCorrectness.Strategy.Materialize.Basic

open String (Pos)
open Regex.Data (Expr)
open Regex.NFA.Semantics.Backtracking (Tree)
open Regex.Strategy (EquivMaterializedUpdate materializeRegexGroups slotsBuffer)

public section

namespace Regex.IsSearchRegex.Ordered

variable {s : String} {re : Regex} {bufferSize : Nat} {pos : Pos s} {matched : Buffer s bufferSize}

/-- A returned buffer is the materialization of a capture derivation for the winning leaf. -/
theorem captureNextBuf_soundness' (h : re.captureNextBuf bufferSize pos = .some matched)
    (isr : IsSearchRegex re) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      isr.expr.Captures pos' pos'' groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched := by
  rw [isr.captureNextBuf_eq_ordered] at h
  obtain ⟨⟨a, b, writes⟩, hit, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨le, first⟩ := Expr.Ordered.firstAtOrAfter_some hit
  obtain ⟨groups, cap, project⟩ :=
    Expr.Ordered.materialized_captures_of_mem_leaves isr.disj (Tree.mem_leaves_of_first first)
  refine ⟨a, b, groups, le, cap, fun tag => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · simp only [slotsBuffer, Vector.getElem_ofFn, (project tag).1]
    cases (materializeRegexGroups groups tag).map Prod.fst <;> simp
  · simp only [slotsBuffer, Vector.getElem_ofFn, (project tag).2]
    cases (materializeRegexGroups groups tag).map Prod.snd <;> simp

/-- When the buffer has room for group zero, its first two slots record the match span. -/
theorem captureNextBuf_soundness (h : re.captureNextBuf bufferSize pos = .some matched)
    (isr : IsSearchRegex re) (le : 2 ≤ bufferSize) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      isr.expr.Captures pos' pos'' groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      matched[0] = .pos pos' ∧
      matched[1] = .pos pos'' := by
  obtain ⟨a, b, groups, start, cap, eqv⟩ := captureNextBuf_soundness' h isr
  refine ⟨a, b, groups, start, cap, eqv, ?_⟩
  apply (eqv.eq 0 (by omega) a b).mp
  cases cap
  simp [materializeRegexGroups]

/-- A failed search has no capture derivation starting at or after the requested position. -/
theorem captureNextBuf_completeness (h : re.captureNextBuf bufferSize pos = .none)
    (isr : IsSearchRegex re) :
    ¬ ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      isr.expr.Captures pos' pos'' groups := by
  rw [isr.captureNextBuf_eq_ordered, Option.map_eq_none_iff] at h
  exact Expr.Ordered.firstAtOrAfter_none_iff.mp h

/-- A returned slice has the endpoints of a capture derivation. -/
theorem searchNext_some {slice} (h : re.searchNext pos = .some slice) (isr : IsSearchRegex re) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      isr.expr.Captures pos' pos'' groups ∧
      slice.startInclusive = (searchNext_str_eq_some h ▸ pos') ∧
      slice.endExclusive = (searchNext_str_eq_some h ▸ pos'') := by
  simp [Regex.searchNext] at h
  match hit : re.captureNextBuf 2 pos with
  | .none => simp [hit] at h
  | .some matched =>
    obtain ⟨a, b, groups, le, cap, _, openSlot, closeSlot⟩ :=
      captureNextBuf_soundness hit isr (Nat.le_refl _)
    exact ⟨a, b, groups, le, cap, by grind, by grind⟩

end Regex.IsSearchRegex.Ordered

namespace Regex.IsSearchRegex

/-- Decide whether a match exists at or after `pos`, without storing any capture slots. -/
def decideSearchProblem {s : String} {re : Regex} (isr : IsSearchRegex re) (pos : Pos s) :
    Decidable (RegexCorrectness.Spec.SearchProblem isr.expr pos) :=
  match h : re.captureNextBuf 0 pos with
  | some _ => .isTrue <| by
    obtain ⟨a, b, groups, le, cap, _⟩ := Ordered.captureNextBuf_soundness' h isr
    exact ⟨a, b, groups, le, cap⟩
  | none => .isFalse (Ordered.captureNextBuf_completeness h isr)

end Regex.IsSearchRegex

end
