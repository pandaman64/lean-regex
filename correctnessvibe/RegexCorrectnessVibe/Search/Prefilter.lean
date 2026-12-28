module

public import RegexCorrectnessVibe.Backtracking.Search
public import RegexCorrectness.Regex.Basic
import RegexCorrectness.Regex.OptimizationInfo
import Regex.Data.String

open Regex (NFA)
open String (Pos)

public section

namespace Regex.IsSearchRegex

open Regex.NFA.Semantics.Backtracking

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

end Regex.IsSearchRegex

end
