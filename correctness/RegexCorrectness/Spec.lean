module

public import RegexCorrectness.Data.Expr.Semantics

open Regex.Data (Expr CaptureGroups)
open String (Pos)

namespace RegexCorrectness.Spec

/-- A capture derivation exists at or after `pos`.

This proposition expresses existence, not priority. `Expr.Ordered.firstAtOrAfter` selects the
first successful leaf at the earliest successful start. The engine and public search correctness
theorems use that ordered result; their soundness and completeness corollaries use `SearchProblem`.
-/
@[expose]
public def SearchProblem {s : String} (e : Expr) (pos : Pos s) : Prop :=
  ∃ (pos' pos'' : Pos s) (groups : CaptureGroups s), pos ≤ pos' ∧ e.Captures pos' pos'' groups

end RegexCorrectness.Spec
