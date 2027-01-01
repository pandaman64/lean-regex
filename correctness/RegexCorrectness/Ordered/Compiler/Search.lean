module

public import RegexCorrectness.Ordered.Compiler.Correctness
public import RegexCorrectness.Ordered.ExprTree.Search
import all RegexCorrectness.Ordered.ExprTree.Search
import Regex.Data.String

open String (Pos)
open Regex.NFA.Semantics.Backtracking (historySlots)

public section

namespace Regex.Data.Expr.Ordered

/-- The Expr and compiled NFA choose the same earliest start, endpoint, and
all capture slots, or both fail. This includes search from or through EOF. -/
theorem firstAtOrAfter_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (firstAtOrAfter e p).map (fun (start, stop, writes) => (start, stop, historySlots writes)) =
      NFA.Semantics.Backtracking.firstAtOrAfter (NFA.compile e).nodes (NFA.compile e).start p := by
  rw [firstAtOrAfter, NFA.Semantics.Backtracking.firstAtOrAfter_eq, ← first_compile_eq]
  cases ht : (tree e p).first with
  | some r => rfl
  | none =>
    simp only [Option.map_none]
    split
    next => rfl
    next h => exact firstAtOrAfter_compile_eq e (p.next h)
termination_by p

end Regex.Data.Expr.Ordered

end
