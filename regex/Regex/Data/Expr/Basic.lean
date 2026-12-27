module

public import Regex.Data.Anchor
public import Regex.Data.Classes

namespace Regex.Data

/--
An inductive type that represents a regular expression.
-/
public inductive Expr : Type where
  | empty : Expr
  | epsilon : Expr
  | anchor : Anchor → Expr
  | char : Char → Expr
  | group : Nat → Expr → Expr
  | alternate : Expr → Expr → Expr
  | concat : Expr → Expr → Expr
  /-- Unbounded repetition. `required` distinguishes `+` from `*`;
  `greedy` orders the repeat and exit branches. -/
  | loop (required greedy : Bool) (body : Expr) : Expr
  | classes : Classes → Expr
deriving Repr, Inhabited

/-- Conservative structural test for bodies with no empty successful match. -/
public def Expr.mustConsume : Expr → Bool
  | .char _ | .classes _ => true
  | .group _ e => e.mustConsume
  | .concat a b => a.mustConsume || b.mustConsume
  | .alternate a b => a.mustConsume && b.mustConsume
  | .loop required _ e => required && e.mustConsume
  | _ => false

end Regex.Data
