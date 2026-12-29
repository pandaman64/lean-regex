module

public import Regex.Data.Expr.Basic
import Regex.Data.String
public import RegexCorrectnessVibe.Backtracking.Tree

open Regex.NFA.Semantics.Backtracking (Tree)

@[expose] public section

namespace Regex.Data.Expr.Ordered
abbrev Writes (s : String) := List (Nat × s.Pos)
abbrev Result (s : String) := s.Pos × Writes s

/-- Which child contained the last read? Unary constructors are transparent. -/
inductive Read where
  | here | left (r : Read) | right (r : Read)

abbrev Mark := Option Read

def lhs : Mark → Mark | some (.left r) => some r | _ => none
def rhs : Mark → Mark | some (.right r) => some r | _ => none

structure Hit (s : String) where
  stop : s.Pos
  writes : Writes s := []
  last : Mark := none

variable {s : String}
abbrev Meaning (s : String) := s.Pos → Mark → Tree (Hit s)

def choice (g : Bool) (a b : Tree (Hit s)) := if g then Tree.fork a b else Tree.fork b a

/-- After the first iteration, only a strictly advancing iteration can finish.
An empty first iteration still has an exit, but no second attempt. -/
def more (g : Bool) (body : Meaning s) (x : Hit s) : Tree (Hit s) :=
  let again := match x.last with
    | none => Tree.fail
    | some r => (body x.stop (some r)).bind fun y =>
      if _h : x.stop < y.stop then
        more g body { y with writes := x.writes ++ y.writes }
      else .fail
  choice g again (.done x)
termination_by x.stop
decreasing_by exact _h

def atom (ok : Char → Bool) : Meaning s := fun p _ =>
  if h : p ≠ s.endPos then
    if ok (p.get h) then .done ⟨p.next h, [], some .here⟩ else .fail
  else .fail

/-- `none` is fresh. `some r` means this subexpression previously finished
at p with its last character read at r. No input mark survives a read.
A result with last = none made no reads in this invocation. -/
def eval : Expr → Meaning s
  | .empty => fun _ _ => .fail
  | .epsilon => fun p _ => .done ⟨p, [], none⟩
  | .anchor a => fun p _ => if a.test p then .done ⟨p, [], none⟩ else .fail
  | .char c => atom (· == c)
  | .classes cs => atom (fun c => decide (c ∈ cs))
  | .alternate a b => fun p m => .fork
      ((eval a p (lhs m)).bind fun x => .done { x with last := x.last.map .left })
      ((eval b p (rhs m)).bind fun x => .done { x with last := x.last.map .right })
  | .concat a b => fun p m =>
      (eval a p (lhs m)).bind fun x =>
        -- If the last read was on the left, the right already ran empty.
        if x.stop = p ∧ (lhs m).isSome then .fail else
        (eval b x.stop (if x.stop = p then rhs m else none)).bind fun y =>
          .done ⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩
  | .group tag a => fun p m =>
      (eval a p m).bind fun x =>
        if x.stop = p ∧ m.isSome then .fail else
        .done { x with writes := (2*tag,p) :: x.writes ++ [(2*tag+1,x.stop)] }
  | .loop req g a => fun p m =>
      -- A nonnullable star shares the initial choice with the repeat choice.
      if !req && a.mustConsume && m.isSome then .fail else
      let take := (eval a p m).bind fun x =>
        if x.stop = p ∧ m.isSome then .fail else
        more g (eval a) x
      if req then take else choice g take (.done ⟨p, [], none⟩)

def tree (e : Expr) (p : s.Pos) : Tree (Result s) :=
  (eval e p none).bind fun x => .done (x.stop, x.writes)


end Regex.Data.Expr.Ordered
