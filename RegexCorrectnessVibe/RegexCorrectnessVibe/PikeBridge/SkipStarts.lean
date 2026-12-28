module

public import RegexCorrectnessVibe.UnanchoredSpec
public import RegexCorrectness.Regex.Basic
import RegexCorrectness.Regex.OptimizationInfo
import Regex.Data.String

open Regex (NFA)
open String (Pos)

public section

namespace Regex.Data.Expr.Ordered

/-- Skipping `[p, q)` preserves the start, endpoint, and slots of the first
ordered result if no anchored search succeeds in that interval. -/
theorem firstAtOrAfter_eq_of_skip {s : String} {code : Array NFA.Node} {entry : Nat}
    {p q : Pos s} (hpq : p ≤ q)
    (skip : ∀ r, p ≤ r → r < q → anchoredFirst code entry r = none) :
    firstAtOrAfter code entry p = firstAtOrAfter code entry q := by
  rcases Pos.lt_or_eq_of_le hpq with hpq' | rfl
  · have ne : p ≠ s.endPos := Pos.ne_endPos_of_lt hpq'
    rw [firstAtOrAfter_eq code entry p, skip p (Pos.le_refl _) hpq', dite_eq_right ne]
    exact firstAtOrAfter_eq_of_skip (Pos.next_le_of_lt hpq')
      (fun r hnr => skip r (Pos.le_trans Pos.le_next hnr))
  · rfl
termination_by p

/-- The capture prefilter preserves the entire ordered result when each
anchored success witnesses a capture of the search regex's expression. The
witness need not relate the path's slots to the capture groups. -/
theorem firstAtOrAfter_eq_of_findStart {s : String} {re : Regex} (isr : re.IsSearchRegex)
    {code : Array NFA.Node} {entry : Nat} (p : Pos s)
    (captures : ∀ (r e : Pos s) (slots : Slots s),
      anchoredFirst code entry r = some (e, slots) → ∃ groups, isr.expr.Captures r e groups) :
    firstAtOrAfter code entry p =
      firstAtOrAfter code entry (re.optimizationInfo.findStart p) := by
  apply firstAtOrAfter_eq_of_skip Regex.OptimizationInfo.findStart_le_pos
  intro r hpr hrq
  cases hit : anchoredFirst code entry r with
  | none => rfl
  | some result =>
    rcases result with ⟨e, slots⟩
    obtain ⟨groups, cap⟩ := captures r e slots hit
    exact (Regex.OptimizationInfo.findStart_completeness isr.optimizationInfo_eq hpr hrq cap).elim

end Regex.Data.Expr.Ordered

end
