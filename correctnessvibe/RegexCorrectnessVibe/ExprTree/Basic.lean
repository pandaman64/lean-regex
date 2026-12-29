module

public import Regex.Data.Expr.Basic
import Regex.Data.String
public import RegexCorrectnessVibe.Backtracking.Tree

open Regex.NFA.Semantics.Backtracking (Tree)
set_option autoImplicit false

@[expose]
public section

namespace Regex.Data.Expr.Ordered

-- Frames remember both where we came from and what remains to do.
deriving instance DecidableEq for Expr

inductive Frame where
  | concatLeft (right : Expr)
  | concatRight (left : Expr)
  | altLeft (right : Expr)
  | altRight (left : Expr)
  | groupBody (tag : Nat)
  | loopBody (required greedy : Bool)
  deriving DecidableEq

abbrev Context := List Frame

inductive Cursor where
  | enter (expr : Expr) (ctx : Context)
  | close (tag : Nat) (body : Expr) (ctx : Context)
  | back (required greedy : Bool) (body : Expr) (ctx : Context)
  | accept
  deriving DecidableEq

-- Concat is administrative: do not make it a visited state.
def enter (e : Expr) (ctx : Context) : Cursor :=
  match e with
  | .concat l r => enter l (.concatLeft r :: ctx)
  | _ => .enter e ctx

-- Walk out of the completed subexpression. Rebuild it while unwinding so
-- a containing frame has the same static body on every loop iteration.
def resume (finished : Expr) (ctx : Context) : Cursor :=
  match ctx with
  | [] => .accept
  | .concatLeft r :: rest => enter r (.concatRight finished :: rest)
  | .concatRight l :: rest => resume (.concat l finished) rest
  | .altLeft r :: rest => resume (.alternate finished r) rest
  | .altRight l :: rest => resume (.alternate l finished) rest
  | .groupBody tag :: rest => .close tag finished rest
  | .loopBody required greedy :: rest => .back required greedy finished rest

inductive Step where
  | reject | accept
  | epsilon (next : Cursor)
  | anchor (a : Anchor) (next : Cursor)
  | char (c : Char) (next : Cursor)
  | classes (cs : Classes) (next : Cursor)
  | save (slot : Nat) (next : Cursor)
  | fork (left right : Cursor)

def ordered (greedy : Bool) (again exit : Cursor) : Step :=
  if greedy then .fork again exit else .fork exit again

def step : Cursor → Step
  | .accept => .accept
  | .close tag body ctx => .save (2 * tag + 1) (resume (.group tag body) ctx)
  | .back required greedy body ctx =>
    ordered greedy (enter body (.loopBody required greedy :: ctx))
      (resume (.loop required greedy body) ctx)
  | .enter e ctx =>
    match e with
    | .empty => .reject
    | .epsilon => .epsilon (resume e ctx)
    | .anchor a => .anchor a (resume e ctx)
    | .char c => .char c (resume e ctx)
    | .classes cs => .classes cs (resume e ctx)
    | .group tag body => .save (2 * tag) (enter body (.groupBody tag :: ctx))
    | .alternate l r => .fork (enter l (.altLeft r :: ctx)) (enter r (.altRight l :: ctx))
    | .concat _ _ => .epsilon (enter e ctx) -- unreachable from normalized cursors
    | .loop required greedy body =>
      let again := enter body (.loopBody required greedy :: ctx)
      if required then .epsilon again
      else if body.mustConsume then .epsilon (.back required greedy body ctx)
      else ordered greedy again (resume e ctx)

/-- Static cursors, in the order in which the compiler allocates their
corresponding instructions. No NFA or instruction array is constructed. -/
def cursorOrder (ctx : Context) (e : Expr) : Array Cursor :=
  match e with
  | .concat l r => cursorOrder (.concatRight l :: ctx) r ++ cursorOrder (.concatLeft r :: ctx) l
  | .alternate l r =>
    cursorOrder (.altLeft r :: ctx) l ++ cursorOrder (.altRight l :: ctx) r ++ #[.enter e ctx]
  | .group tag body =>
    #[.close tag body ctx] ++ cursorOrder (.groupBody tag :: ctx) body ++ #[.enter e ctx]
  | .loop req greedy body =>
    #[.back req greedy body ctx] ++ cursorOrder (.loopBody req greedy :: ctx) body ++ #[.enter e ctx]
  | _ => #[.enter e ctx]


def controlTable (e : Expr) : Array Cursor := #[.accept] ++ cursorOrder [] e

abbrev Writes (s : String) := List (Nat × s.Pos)

/-- Successful endpoints paired with writes in execution order. -/
abbrev Result (s : String) := s.Pos × Writes s

def run {s : String} : Nat → Cursor → s.Pos → List Cursor → Writes s → Tree (s.Pos × Writes s)
  | 0, _, _, _, _ => .fail
  | n + 1, cur, p, seen, writes =>
    if cur ∈ seen then .fail else
    let seen' := cur :: seen
    match step cur with
    | .reject => .fail
    | .accept => .done (p, writes.reverse)
    | .epsilon k => run n k p seen' writes
    | .anchor a k => if a.test p then run n k p seen' writes else .fail
    | .char c k => if h : p ≠ s.endPos then
        if p.get h = c then run n k (p.next h) [] writes else .fail
      else .fail
    | .classes cs k => if h : p ≠ s.endPos then
        if p.get h ∈ cs then run n k (p.next h) [] writes else .fail
      else .fail
    | .save slot k => run n k p seen' ((slot, p) :: writes)
    | .fork l r => .fork (run n l p seen' writes) (run n r p seen' writes)


abbrev budget {s : String} (p : s.Pos) (size : Nat) (seen : List Cursor) : Nat :=
  (s.utf8ByteSize - p.offset.byteIdx) * (size + 1) + (size - seen.length) + 1



/-- Ordered syntax semantics at exactly `p`. Each branch remembers the cursors
it has visited since the last successful read. -/
def tree {s : String} (e : Expr) (p : s.Pos) : Tree (Result s) :=
  run (budget p (controlTable e).size []) (enter e []) p [] []

end Regex.Data.Expr.Ordered

end
