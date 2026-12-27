module

import all Regex.Data.Expr
public import RegexCorrectnessVibe.Linden

open String (Pos)
open Regex.Data (Anchor Classes)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

/-- A control point is identified by its address, not by its input position
or the capture history. In particular a star's entry and loop are distinct. -/
inductive Control where
  | accept
  | reject
  | jump (next : Nat)
  | choice (first second : Nat)
  | anchor (a : Anchor) (next : Nat)
  | char (c : Char) (next : Nat)
  | classes (cs : Classes) (next : Nat)
  | write (slot next : Nat)

structure Graph where
  code : Array Control
  entry : Nat

def emit (code : Array Control) (control : Control) : Graph :=
  ⟨code.push control, code.size⟩

def choose (greedy : Bool) (body exit : Nat) : Control :=
  if greedy then .choice body exit else .choice exit body

/-- Lower expressions without calling the production NFA compiler. A star
shares one body between a fresh entrance and the back edge. No local
"one empty iteration" rule is used: repetition is governed by revisits. -/
def lower (code : Array Control) (exit : Nat) : Expr → Graph
  | .empty => emit code .reject
  | .epsilon => emit code (.jump exit)
  | .anchor a => emit code (.anchor a exit)
  | .char c => emit code (.char c exit)
  | .classes cs => emit code (.classes cs exit)
  | .group tag e =>
    let close := emit code (.write (2 * tag + 1) exit)
    let body := lower close.code close.entry e
    emit body.code (.write (2 * tag) body.entry)
  | .concat l r =>
    let right := lower code exit r
    lower right.code right.entry l
  | .alternate l r =>
    let left := lower code exit l
    let right := lower left.code exit r
    emit right.code (.choice left.entry right.entry)
  | .star greedy e =>
    let loop := emit code .reject
    let body := lower loop.code loop.entry e
    let branch := choose greedy body.entry exit
    let entry := emit body.code branch
    { entry with code := entry.code.setIfInBounds loop.entry branch }

def graph (e : Expr) : Graph := lower #[.accept] 0 e

abbrev Slots (s : String) := Nat → Option (Pos s)

/-- Enumerate the ordered, cycle-free paths. Siblings do not share a visited
set: this is depth-first search, not PikeVM's cross-thread deduplication. -/
def explore {s : String} (code : Array Control) :
    Nat → Nat → Pos s → List Nat → Slots s → Linden.Tree (Pos s × Slots s)
  | 0, _, _, _, _ => .fail
  | fuel + 1, pc, p, visited, slots =>
    if pc ∈ visited then .fail else
    let seen := pc :: visited
    match code[pc]? with
    | none | some .reject => .fail
    | some .accept => .done (p, slots)
    | some (.jump next) => explore code fuel next p seen slots
    | some (.choice l r) =>
      .fork (explore code fuel l p seen slots) (explore code fuel r p seen slots)
    | some (.anchor a next) =>
      if a.test p then explore code fuel next p seen slots else .fail
    | some (.char c next) =>
      if h : p ≠ s.endPos then
        if p.get h = c then explore code fuel next (p.next h) [] slots else .fail
      else .fail
    | some (.classes cs next) =>
      if h : p ≠ s.endPos then
        if p.get h ∈ cs then explore code fuel next (p.next h) [] slots else .fail
      else .fail
    | some (.write i next) =>
      explore code fuel next p seen (fun j => if j = i then some p else slots j)

/-- Per path, at most `code.size` distinct controls can execute at a single
position. Every consuming step advances at least one byte. The extra control
per position also lets the interpreter identify a failed revisit. -/
def tree {s : String} (e : Expr) (p : Pos s) : Linden.Tree (Pos s × Slots s) :=
  let program := graph e
  explore program.code ((Linden.remaining p + 1) * (program.code.size + 1))
    program.entry p [] (fun _ => none)

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Linden

/-- The preferred anchored result under ordered control-point semantics. -/
def observeLean {s : String} (e : Expr) (p : Pos s) (tags : List Nat) : Observation := do
  let (q, slots) ← (Ordered.tree e p).first
  return (q.offset.byteIdx, tags.map fun tag => do
    let l ← slots (2 * tag)
    let r ← slots (2 * tag + 1)
    return (l.offset.byteIdx, r.offset.byteIdx))

end Regex.Data.Expr.Linden

end
