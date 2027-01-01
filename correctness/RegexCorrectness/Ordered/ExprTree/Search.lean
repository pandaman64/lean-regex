module

public import RegexCorrectness.Ordered.ExprTree.Basic
import Regex.Data.String

open String (Pos)

public section

namespace Regex.Data.Expr.Ordered

/-- At each valid start, run a fresh anchored search. An earlier start takes
priority even if a later start could reach a successful leaf sooner. -/
def firstAtOrAfter {s : String} (e : Expr) (p : Pos s) : Option (Pos s × Result s) :=
  match (tree e p).first with
  | some r => some (p, r)
  | none => if h : p = s.endPos then none else firstAtOrAfter e (p.next h)
termination_by p

end Regex.Data.Expr.Ordered

end
