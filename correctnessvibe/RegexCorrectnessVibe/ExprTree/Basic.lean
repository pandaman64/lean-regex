module

public import Regex.Data.Expr.Basic
import Regex.Data.String
public import RegexCorrectnessVibe.Backtracking.Tree

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)

public section

namespace Regex.Data.Expr.Ordered

/-- A syntax occurrence, represented by the child choices from the occurrence
back to the root. Unary children use `false`. -/
abbrev Address := List Bool

inductive Phase where
  | entry | close | backedge | accept
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure Key where
  address : Address
  phase : Phase
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

/-- A successful branch retains writes in execution order, before last-write
projection. Even two branches with identical observations remain distinct leaves. -/
abbrev Result (s : String) := Pos s × List (Nat × Pos s)

private inductive Action where
  | reject | accept | epsilon
  | anchor (a : Anchor)
  | char (c : Char)
  | classes (cs : Classes)
  | openGroup (tag : Nat) (body : Expr)
  | closeGroup (tag : Nat)
  | alternate (left right : Expr)
  | loopEntry (required greedy : Bool) (body : Expr)
  | loopBackedge (greedy : Bool) (body : Expr)

private abbrev Continuation := List (Key × Action)

/-- Schedule a subexpression before the continuation. Concatenation itself
has no execution action, and introduces no revisit key. -/
private def enter (addr : Address) (e : Expr) (k : Continuation) : Continuation :=
  let push := fun a => (⟨addr, .entry⟩, a) :: k
  match e with
  | .empty => push .reject
  | .epsilon => push .epsilon
  | .anchor a => push (.anchor a)
  | .char c => push (.char c)
  | .classes cs => push (.classes cs)
  | .group tag body => push (.openGroup tag body)
  | .alternate l r => push (.alternate l r)
  | .concat l r => enter (false :: addr) l (enter (true :: addr) r k)
  | .loop required greedy body => push (.loopEntry required greedy body)

/-- The finite set of action keys available at each input position. This is
computed from the Expr alone; it does not count dynamic continuation frames. -/
private def keys (addr : Address) (e : Expr) : List Key :=
  match e with
  | .concat l r => keys (false :: addr) l ++ keys (true :: addr) r
  | .alternate l r => ⟨addr, .entry⟩ :: (keys (false :: addr) l ++ keys (true :: addr) r)
  | .group _ body => ⟨addr, .entry⟩ :: ⟨addr, .close⟩ :: keys (false :: addr) body
  | .loop _ _ body => ⟨addr, .entry⟩ :: ⟨addr, .backedge⟩ :: keys (false :: addr) body
  | _ => [⟨addr, .entry⟩]

private def remaining {s : String} (p : Pos s) : Nat := s.utf8ByteSize - p.offset.byteIdx

private theorem remaining_next_lt {s : String} {p : Pos s} (h : p ≠ s.endPos) :
    remaining (p.next h) < remaining p := by
  have step := Pos.Raw.lt_iff.mp (Pos.lt_iff.mp (Pos.lt_next (h := h)))
  have bounded := Pos.byteIdx_offset_le_utf8ByteSize (p := p.next h)
  unfold remaining
  omega

private theorem length_erase_lt {a : Key} {xs : List Key} (h : a ∈ xs) :
    (xs.erase a).length < xs.length := by
  rw [List.length_erase_of_mem h]
  cases xs with
  | nil => simp at h
  | cons => simp

/-- The observable action of one continuation head. Successors are still
syntax continuations, not instruction addresses. -/
private inductive Step where
  | reject | accept
  | epsilon (next : Continuation)
  | anchor (a : Anchor) (next : Continuation)
  | char (c : Char) (next : Continuation)
  | classes (cs : Classes) (next : Continuation)
  | save (slot : Nat) (next : Continuation)
  | choice (first second : Continuation)

private def orderedChoice (greedy : Bool) (again exit : Continuation) : Step :=
  if greedy then .choice again exit else .choice exit again

private def expand (key : Key) (action : Action) (rest : Continuation) : Step :=
  let addr := key.address
  match action with
  | .reject => .reject
  | .accept => .accept
  | .epsilon => .epsilon rest
  | .anchor a => .anchor a rest
  | .char c => .char c rest
  | .classes cs => .classes cs rest
  | .openGroup tag body =>
    let close := (⟨addr, .close⟩, .closeGroup tag) :: rest
    .save (2 * tag) (enter (false :: addr) body close)
  | .closeGroup tag => .save (2 * tag + 1) rest
  | .alternate l r => .choice (enter (false :: addr) l rest) (enter (true :: addr) r rest)
  | .loopEntry required greedy body =>
    let back := (⟨addr, .backedge⟩, .loopBackedge greedy body) :: rest
    let again := enter (false :: addr) body back
    if required then .epsilon again
    else if body.mustConsume then .epsilon back
    else orderedChoice greedy again rest
  | .loopBackedge greedy body =>
    let again := enter (false :: addr) body ((key, action) :: rest)
    orderedChoice greedy again rest

/-- Run a continuation with path-local revisit checks. The remaining bytes
strictly decrease on successful reads. Otherwise an action takes its key out
of `fresh`, in both children of a fork independently. -/
private def run {s : String} (all : List Key) (k : Continuation) (p : Pos s)
    (fresh : List Key) (writesRev : List (Nat × Pos s)) : Tree (Result s) :=
  match k with
  | [] => .fail
  | (key, action) :: rest =>
    if _hv : key ∈ fresh then
      let fresh' := fresh.erase key
      match expand key action rest with
      | .reject => .fail
      | .accept => .done (p, writesRev.reverse)
      | .epsilon next => run all next p fresh' writesRev
      | .anchor a next => if a.test p then run all next p fresh' writesRev else .fail
      | .char c next =>
        if h : p ≠ s.endPos then
          if p.get h = c then run all next (p.next h) all writesRev else .fail
        else .fail
      | .classes cs next =>
        if h : p ≠ s.endPos then
          if p.get h ∈ cs then run all next (p.next h) all writesRev else .fail
        else .fail
      | .save slot next => run all next p fresh' ((slot, p) :: writesRev)
      | .choice first second =>
        .fork (run all first p fresh' writesRev) (run all second p fresh' writesRev)
    else .fail
termination_by (remaining p, fresh.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (length_erase_lt _hv)
    | exact Prod.Lex.left _ _ (remaining_next_lt h)

/-- Ordered Expr semantics at an exact starting position, with empty capture
history. No compilation or NFA exploration is used by the evaluator. -/
def tree {s : String} (e : Expr) (p : Pos s) : Tree (Result s) :=
  let final : Key := ⟨[], .accept⟩
  let all := final :: keys [] e
  run all (enter [] e [(final, .accept)]) p all []

end Regex.Data.Expr.Ordered

end
