module

public import RegexCorrectness.Ordered.ExprTree.Search
public import Regex.Data.String
import RegexCorrectness.Ordered.ExprTree.SearchFacts
import RegexCorrectness.Ordered.ExprTree.Captures
import RegexCorrectness.Ordered.Backtracking.Tree

public section

namespace Regex.Data.Expr.Ordered

open _root_.String (Pos PosPlusOne Slice)

variable {s : String}
open Regex.NFA.Semantics.Backtracking (Tree)

/-- One leftmost-first result, before projecting its writes into a buffer. -/
structure SearchHit (s : String) where
  start : Pos s
  stop : Pos s
  writes : List (Nat × Pos s)
  le : start ≤ stop

def SearchHit.toSlice (h : SearchHit s) : Slice := ⟨s, h.start, h.stop, h.le⟩

def firstHit (e : Expr) (p : Pos s) : Option (SearchHit s) :=
  match h : firstAtOrAfter e p with
  | none => none
  | some (a, b, writes) =>
    some ⟨a, b, writes, by
      have leaf := Tree.mem_leaves_of_first (firstAtOrAfter_some h).2
      obtain ⟨_, cap, _⟩ := captures_of_mem_leaves leaf
      exact cap.le⟩

theorem firstHit_project (e : Expr) (p : Pos s) :
    (firstHit e p).map (fun h => (h.start, h.stop, h.writes)) = firstAtOrAfter e p := by
  unfold firstHit
  split <;> rename_i h <;> exact h.symm

/-- Advance from the search cursor, not from the start of the winning match. -/
def advance (p : PosPlusOne s) (valid : p.isValid) (stop : Pos s) : PosPlusOne s :=
  if p < .pos stop then .pos stop else p.next valid

theorem lt_advance (p : PosPlusOne s) (valid : p.isValid) (stop : Pos s) :
    p < advance p valid stop := by
  unfold advance
  split
  · assumption
  · exact PosPlusOne.lt_next p valid

def next? (e : Expr) (p : PosPlusOne s) : Option (SearchHit s × PosPlusOne s) :=
  if valid : p.isValid then
    (firstHit e (p.asPos valid)).map (fun hit => (hit, advance p valid hit.stop))
  else none

theorem lt_of_next?_some {e : Expr} {p q : PosPlusOne s} {hit : SearchHit s}
    (h : next? e p = some (hit, q)) : p < q := by
  unfold next? at h
  split at h
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact lt_advance ..
  · contradiction

/-- Ordered iteration from an arbitrary cursor, including EOF and the sentinel. -/
def all (e : Expr) (p : PosPlusOne s) : List (SearchHit s) :=
  match _h : next? e p with
  | none => []
  | some (hit, q) => hit :: all e q
termination_by p
decreasing_by exact lt_of_next?_some _h

end Regex.Data.Expr.Ordered