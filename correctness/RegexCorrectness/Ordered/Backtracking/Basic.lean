module

public import Regex.NFA.Compile.Basic
public import RegexCorrectness.Ordered.Backtracking.Tree
public import RegexCorrectness.Ordered.Backtracking.Slots

open Regex.Data (Expr)
open String (Pos)

@[expose]
public section

namespace Regex.NFA.Semantics.Backtracking

def remaining {s : String} (p : Pos s) : Nat := s.utf8ByteSize - p.offset.byteIdx

def budget {s : String} (size : Nat) (p : Pos s) (seen : List Nat) : Nat :=
  remaining p * (size + 1) + (size - seen.length) + 1

/-- Enumerate the ordered, cycle-free paths. Siblings do not share a visited
set: this is depth-first search, not PikeVM's cross-thread deduplication. -/
def explore {s : String} (code : Array NFA.Node) :
    Nat → Nat → Pos s → List Nat → Slots s → Tree (Pos s × Slots s)
  | 0, _, _, _, _ => .fail
  | fuel + 1, pc, p, visited, slots =>
    if pc ∈ visited then .fail else
    let seen := pc :: visited
    match code[pc]? with
    | none | some .fail => .fail
    | some .done => .done (p, slots)
    | some (.epsilon next) => explore code fuel next p seen slots
    | some (.split l r) =>
      .fork (explore code fuel l p seen slots) (explore code fuel r p seen slots)
    | some (.anchor a next) =>
      if a.test p then explore code fuel next p seen slots else .fail
    | some (.char c next) =>
      if h : p ≠ s.endPos then
        if p.get h = c then explore code fuel next (p.next h) [] slots else .fail
      else .fail
    | some (.sparse cs next) =>
      if h : p ≠ s.endPos then
        if p.get h ∈ cs then explore code fuel next (p.next h) [] slots else .fail
      else .fail
    | some (.save i next) =>
      explore code fuel next p seen (fun j => if j = i then some p else slots j)

/-- Per path, at most `nfa.nodes.size` distinct nodes can execute at a single
position. Every consuming step advances at least one byte. The extra step per
position also lets the interpreter identify a failed revisit. -/
def tree {s : String} (e : Expr) (p : Pos s) : Tree (Pos s × Slots s) :=
  let nfa := NFA.compile e
  explore nfa.nodes (budget nfa.nodes.size p [])
    nfa.start p [] (fun _ => none)

/-- The preferred anchored result under ordered NFA semantics. -/
def observeLean {s : String} (e : Expr) (p : Pos s) (tags : List Nat) : Option (Nat × List (Option (Nat × Nat))) := do
  let (q, slots) ← (tree e p).first
  return (q.offset.byteIdx, tags.map fun tag => do
    let l ← slots (2 * tag)
    let r ← slots (2 * tag + 1)
    return (l.offset.byteIdx, r.offset.byteIdx))

end Regex.NFA.Semantics.Backtracking

end
