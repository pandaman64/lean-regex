module

public import RegexCorrectness.Ordered.Search.Capture
public import RegexCorrectness.Ordered.ExprTree.SearchFacts
public import RegexCorrectness.Spec
import all Regex.Regex.Basic
import all RegexCorrectness.Regex.IsSearchRegex
import all RegexCorrectness.Strategy.Materialize.Basic

open String (Pos)
open Regex.Data (Expr)
open Regex.Strategy (EquivMaterializedUpdate materializeRegexGroups)

public section

namespace Regex.IsSearchRegex

variable {s : String} {re : Regex} {bufferSize : Nat} {pos : Pos s} {matched : Buffer s bufferSize}

/-- A returned buffer is the materialization of a capture derivation for the winning leaf. -/
theorem captureNextBuf_soundness' (h : re.captureNextBuf bufferSize pos = .some matched)
    (s : IsSearchRegex re) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      s.expr.Captures pos' pos'' groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched := by
  rw [s.captureNextBuf_eq_searchBuffer] at h
  exact Expr.Ordered.searchBuffer_soundness s.disj h

/-- No capture derivation starts between the requested position and the winning match. -/
theorem captureNextBuf_soundness_leftmost (h : re.captureNextBuf bufferSize pos = .some matched)
    (isr : IsSearchRegex re) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      isr.expr.Captures pos' pos'' groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      ∀ a b other, pos ≤ a → isr.expr.Captures a b other → pos' ≤ a := by
  rw [isr.captureNextBuf_eq_searchBuffer] at h
  exact Expr.Ordered.searchBuffer_soundness_leftmost isr.disj h

/-- When the buffer has room for group zero, its first two slots record the match span. -/
theorem captureNextBuf_soundness (h : re.captureNextBuf bufferSize pos = .some matched)
    (s : IsSearchRegex re) (le : 2 ≤ bufferSize) :
    ∃ pos' pos'' groups,
      pos ≤ pos' ∧
      s.expr.Captures pos' pos'' groups ∧
      EquivMaterializedUpdate (materializeRegexGroups groups) matched ∧
      matched[0] = .pos pos' ∧
      matched[1] = .pos pos'' := by
  obtain ⟨a, b, groups, start, cap, eqv⟩ := captureNextBuf_soundness' h s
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
  rw [isr.captureNextBuf_eq_searchBuffer] at h
  exact Expr.Ordered.searchBuffer_none_iff.mp h

theorem captureNextBuf_completeness' (h : re.captureNextBuf bufferSize pos = .none)
    (isr : IsSearchRegex re) (pos' pos'' : Pos s) (groups : Data.CaptureGroups s)
    (le : pos ≤ pos') (c : isr.expr.Captures pos' pos'' groups) : False :=
  captureNextBuf_completeness h isr ⟨pos', pos'', groups, le, c⟩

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

/-- Decide whether a match exists at or after `pos`, without storing any capture slots. -/
def decideSearchProblem {s : String} {re : Regex} (isr : IsSearchRegex re) (pos : Pos s) :
    Decidable (RegexCorrectness.Spec.SearchProblem isr.expr pos) :=
  match h : re.captureNextBuf 0 pos with
  | some _ => .isTrue <| by
    obtain ⟨a, b, groups, le, cap, _⟩ := captureNextBuf_soundness' h isr
    exact ⟨a, b, groups, le, cap⟩
  | none => .isFalse (captureNextBuf_completeness h isr)

end Regex.IsSearchRegex

end
