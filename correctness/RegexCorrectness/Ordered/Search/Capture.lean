module

public import RegexCorrectness.Ordered.Search.Buffer
public import RegexCorrectness.Ordered.Compiler.Search
public import RegexCorrectness.Ordered.Search.ExprBuffer
public import RegexCorrectness.Ordered.Search.Prefilter
public import RegexCorrectness.Ordered.ExprTree.Search
import RegexCorrectness.Ordered.ExprTree.Prefilter
import RegexCorrectness.Ordered.ExprTree.Materialize
import RegexCorrectness.Ordered.Backtracking.Tree
import all Regex.Regex.Basic
import all Regex.Regex.Captures
import all Regex.Regex.Utilities
import all RegexCorrectness.Regex.IsSearchRegex
import all Regex.Data.String

open String (Pos Slice PosPlusOne)

public section

namespace Regex.IsSearchRegex

open Regex.NFA.Semantics.Backtracking
open Regex.Strategy (slotsBuffer)
open Regex.Data (Expr)

/-- Either engine agrees with ordered DFS; the prefilter skips only failed starts. -/
theorem captureNextBuf_eq_firstAtOrAfter {re : Regex} (isr : re.IsSearchRegex)
    {s : String} (n : Nat) (p : Pos s) :
    re.captureNextBuf n p =
      (firstAtOrAfter re.nfa.nodes re.nfa.start p).map
        (fun (_, _, slots) => slotsBuffer n slots) := by
  have skip := isr.tree_firstAtOrAfter_eq_of_findStart p
  cases engine : re.useBacktracker
  · simp only [Regex.captureNextBuf, engine, Bool.false_eq_true, ↓reduceIte]
    rw [VM.captureNextBuf_eq_firstAtOrAfter, ← skip]
  · simp only [Regex.captureNextBuf, engine, ↓reduceIte]
    rw [Backtracker.captureNextBuf_eq_firstAtOrAfter, ← skip]

/-- The public search buffer agrees with Expr search even when the prefilter skips input. -/
theorem captureNextBuf_eq_searchBuffer {re : Regex} (isr : re.IsSearchRegex)
    {s : String} (n : Nat) (p : Pos s) :
    re.captureNextBuf n p = Expr.Ordered.searchBuffer isr.expr n p := by
  rw [isr.captureNextBuf_eq_firstAtOrAfter, isr.nfa_eq,
    ← Expr.Ordered.firstAtOrAfter_compile_eq, Option.map_map]
  rfl

/-- Both engines return the first Expr result, projected to the requested buffer size. -/
theorem captureNextBuf_eq_ordered {re : Regex} (isr : re.IsSearchRegex)
    {s : String} (n : Nat) (p : Pos s) :
    re.captureNextBuf n p = (Expr.Ordered.firstAtOrAfter isr.expr p).map
      (fun (_, _, writes) => slotsBuffer n (historySlots writes)) :=
  isr.captureNextBuf_eq_searchBuffer n p

/-- Group zero records the chosen search start and the winning leaf's endpoint. -/
theorem get_zero_of_firstAtOrAfter {re : Regex} (isr : re.IsSearchRegex)
    {s : String} {p a b : Pos s} {slots : Slots s} {n : Nat} (hn : 1 < n)
    (hit : firstAtOrAfter re.nfa.nodes re.nfa.start p = some (a, b, slots)) :
    ∃ le : a ≤ b, (⟨(slotsBuffer n slots).toArray⟩ : CapturedGroups s).get 0 = some ⟨s, a, b, le⟩ := by
  have anchored := (firstAtOrAfter_some_iff.mp hit).2.1
  rw [isr.nfa_eq, ← Expr.Ordered.first_compile_eq] at anchored
  obtain ⟨⟨q, writes⟩, hf, eq⟩ := Option.map_eq_some_iff.mp anchored
  cases eq
  obtain ⟨le, h0, h1⟩ := Expr.Ordered.group_zero_of_mem_leaves isr.disj (Tree.mem_leaves_of_first hf)
  use le
  have h0n : 0 < n := by omega
  simp [CapturedGroups.get, getElem?_pos, h0n, hn, slotsBuffer, h0, h1,
    PosPlusOne.isValid_pos, PosPlusOne.pos_le_pos_iff, le]
  exact ⟨rfl, rfl⟩

/-- The public capture API returns exactly the ordered leftmost-first
result, projected to its entire capture buffer (including unset slots). -/
theorem capture_eq_firstAtOrAfter {re : Regex} (isr : re.IsSearchRegex)
    (s : String) :
    re.capture s = (firstAtOrAfter re.nfa.nodes re.nfa.start s.startPos).map
      (fun (_, _, slots) => ⟨(slotsBuffer (re.maxTag + 1) slots).toArray⟩) := by
  have hn : 1 < re.maxTag + 1 := by have := isr.le_maxTag; omega
  unfold Regex.capture Regex.captures Captures.next?
  simp only [String.startPosPlusOne, PosPlusOne.isValid_pos, ↓reduceDIte, PosPlusOne.asPos_pos]
  rw [isr.captureNextBuf_eq_firstAtOrAfter]
  cases hit : firstAtOrAfter re.nfa.nodes re.nfa.start s.startPos with
  | none => rfl
  | some matchResult =>
    obtain ⟨a, b, slots⟩ := matchResult
    obtain ⟨_, h0⟩ := isr.get_zero_of_firstAtOrAfter hn hit
    simp only [Option.map_some]
    split
    · rename_i noGroup
      rw [h0] at noGroup
      contradiction
    · rfl

/-- The public capture API agrees with Expr search on failure and on every slot. -/
theorem capture_eq_ordered {re : Regex} (isr : re.IsSearchRegex) (s : String) :
    re.capture s = (Expr.Ordered.firstAtOrAfter isr.expr s.startPos).map
      (fun (_, _, writes) => ⟨(slotsBuffer (re.maxTag + 1) (historySlots writes)).toArray⟩) := by
  rw [isr.capture_eq_firstAtOrAfter, isr.nfa_eq, ← Expr.Ordered.firstAtOrAfter_compile_eq,
    Option.map_map]
  rfl

end Regex.IsSearchRegex

end
