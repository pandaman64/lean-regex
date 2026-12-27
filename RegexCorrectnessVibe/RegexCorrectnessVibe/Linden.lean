module

import all Regex.Data.Expr
public import RegexCorrectness.Data.Expr.Semantics.Captures
public import RegexCorrectness.Data.Expr.Semantics.GroupMap

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Linden

/-- Ordered, finite backtracking tree for a fixed input. Read and anchor nodes are
contracted; effects on the successful path are kept in the leaf payload. -/
inductive Tree (α : Type) where
  | fail
  | done (a : α)
  | fork (first second : Tree α)

namespace Tree

variable {α β : Type}

/-- Give each successful prefix its continuation, before considering its sibling. -/
def bind (t : Tree α) (k : α → Tree β) : Tree β :=
  match t with
  | .fail => .fail
  | .done a => k a
  | .fork l r => .fork (l.bind k) (r.bind k)

def leaves : Tree α → List α
  | .fail => []
  | .done a => [a]
  | .fork l r => l.leaves ++ r.leaves

def first : Tree α → Option α
  | .fail => none
  | .done a => some a
  | .fork l r => l.first <|> r.first

end Tree

/-- Effects of a successful derivation. `iter` records the point where ECMAScript
clears capture slots, before the body's captures are written. -/
inductive Trace (s : String) where
  | empty
  | group (tag : Nat) (first last : Pos s) (inner : Trace s)
  | concat (left right : Trace s)
  | iter (body : Expr) (head tail : Trace s)

variable {s : String}

def Trace.history : Trace s → CaptureGroups s
  | .empty => .empty
  | .group tag p q t => .group tag p q t.history
  | .concat l r | .iter _ l r => .concat l.history r.history

def clearGroups (gs : GroupMap s) : Expr → GroupMap s
  | .group tag e => clearGroups { groups := gs.groups.update tag .none } e
  | .alternate l r | .concat l r => clearGroups (clearGroups gs l) r
  | .star _ e => clearGroups gs e
  | _ => gs

def Trace.apply (reset : Bool) (gs : GroupMap s) : Trace s → GroupMap s
  | .empty => gs
  | .group tag p q t => (t.apply reset gs).setClosed tag p q
  | .concat l r => r.apply reset (l.apply reset gs)
  | .iter e l r => r.apply reset (l.apply reset (if reset then clearGroups gs e else gs))

abbrev Result (s : String) := Pos s × Trace s

/-- Bounded optional repetitions of one body. Like Linden's progress action, a
zero-width iteration fails, but only that path fails: siblings remain available. -/
def repeatTree (body : Expr) (run : Pos s → Tree (Result s)) (greedy : Bool) :
    Nat → Pos s → Tree (Result s)
  | 0, p => .done (p, .empty)
  | n + 1, p =>
    let stop := Tree.done (p, Trace.empty)
    let step := (run p).bind fun (q, before) =>
      if p < q then
        (repeatTree body run greedy n q).bind fun (r, after) => .done (r, .iter body before after)
      else .fail
    if greedy then .fork step stop else .fork stop step

def remaining (p : Pos s) : Nat := s.utf8ByteSize - p.offset.byteIdx

/-- Linden-style anchored evaluation for `Expr`: left priority, greedy/lazy
branch order and progress checks. This is not a specification of Rust's nullable loops. -/
def tree : Expr → Pos s → Tree (Result s)
  | .empty, _ => .fail
  | .epsilon, p => .done (p, .empty)
  | .anchor a, p => if a.test p then .done (p, .empty) else .fail
  | .char c, p =>
    if h : p ≠ s.endPos then
      if p.get h = c then .done (p.next h, .empty) else .fail
    else .fail
  | .classes cs, p =>
    if h : p ≠ s.endPos then
      if p.get h ∈ cs then .done (p.next h, .empty) else .fail
    else .fail
  | .group tag e, p => (tree e p).bind fun (q, t) => .done (q, .group tag p q t)
  | .alternate l r, p => .fork (tree l p) (tree r p)
  | .concat l r, p => (tree l p).bind fun (q, l') =>
    (tree r q).bind fun (r, r') => .done (r, .concat l' r')
  | .star greedy e, p => repeatTree e (tree e) greedy (remaining p) p

/-- The initial body can succeed without consuming input. Such a success keeps
its captures but cannot loop back into the body at the same position. -/
def entryRepeat (body : Expr) (run : Pos s → Tree (Result s)) (greedy : Bool)
    (p : Pos s) : Tree (Result s) :=
  let stop := Tree.done (p, Trace.empty)
  let enter := (run p).bind fun (q, before) =>
    if p < q then
      (repeatTree body run greedy (remaining q) q).bind fun (r, after) =>
        .done (r, .iter body before after)
    else .done (q, .iter body before .empty)
  if greedy then .fork enter stop else .fork stop enter

/-- The local AST-only experiment: initial empty iterations can participate.
This is not VM semantics (see the nested-repeat counterexample in the tests). -/
def treeLocal : Expr → Pos s → Tree (Result s)
  | .empty, _ => .fail
  | .epsilon, p => .done (p, .empty)
  | .anchor a, p => if a.test p then .done (p, .empty) else .fail
  | .char c, p =>
    if h : p ≠ s.endPos then
      if p.get h = c then .done (p.next h, .empty) else .fail
    else .fail
  | .classes cs, p =>
    if h : p ≠ s.endPos then
      if p.get h ∈ cs then .done (p.next h, .empty) else .fail
    else .fail
  | .group tag e, p => (treeLocal e p).bind fun (q, t) => .done (q, .group tag p q t)
  | .alternate l r, p => .fork (treeLocal l p) (treeLocal r p)
  | .concat l r, p => (treeLocal l p).bind fun (q, l') =>
    (treeLocal r q).bind fun (r, r') => .done (r, .concat l' r')
  | .star greedy e, p => entryRepeat e (treeLocal e) greedy p

abbrev Observation := Option (Nat × List (Option (Nat × Nat)))

def observeTree (t : Tree (Result s)) (tags : List Nat) (reset : Bool) : Observation := do
  let (q, t) ← t.first
  let groups := t.apply reset GroupMap.empty
  return (q.offset.byteIdx, tags.map fun tag =>
    match groups.get tag with
    | .closed l r => some (l.offset.byteIdx, r.offset.byteIdx)
    | _ => none)

def observe (e : Expr) (p : Pos s) (tags : List Nat) (reset : Bool) : Observation :=
  observeTree (tree e p) tags reset

def observeLocal (e : Expr) (p : Pos s) (tags : List Nat) : Observation :=
  observeTree (treeLocal e p) tags false

end Regex.Data.Expr.Linden

end
