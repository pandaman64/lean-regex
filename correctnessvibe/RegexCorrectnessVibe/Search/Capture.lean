module

public import RegexCorrectnessVibe.Search.Buffer
public import RegexCorrectnessVibe.Backtracking.Path
public import RegexCorrectnessVibe.Search.Prefilter
import all Regex.Regex.Basic
import all Regex.Regex.Captures
import all Regex.Regex.Utilities
import all RegexCorrectness.Regex.Basic
import all Regex.Data.String

open String (Pos Slice PosPlusOne)

public section

namespace Regex.IsSearchRegex

open Regex.NFA.Semantics.Backtracking
open Regex.Strategy (slotsBuffer)

/-- Either engine agrees with ordered DFS; the prefilter skips only failed starts. -/
theorem captureNextBuf_eq_firstAtOrAfter {re : Regex} (isr : re.IsSearchRegex)
    {s : String} (n : Nat) (p : Pos s) :
    re.captureNextBuf n p =
      (firstAtOrAfter re.nfa.nodes re.nfa.start p).map
        (fun (_, _, slots) => slotsBuffer n slots) := by
  have skip := firstAtOrAfter_eq_of_findStart isr (code := re.nfa.nodes)
    (entry := re.nfa.start) p (by
      intro a b slots hit
      rw [isr.nfa_eq] at hit
      obtain ⟨groups, _, captures, _, _⟩ := firstAt_compile_captures_history hit
      exact ⟨groups, captures⟩)
  cases engine : re.useBacktracker
  · simp only [Regex.captureNextBuf, engine, Bool.false_eq_true, ↓reduceIte]
    rw [VM.captureNextBuf_eq_firstAtOrAfter, ← skip]
  · simp only [Regex.captureNextBuf, engine, ↓reduceIte]
    rw [Backtracker.captureNextBuf_eq_firstAtOrAfter, ← skip]

/-- Group zero uses the chosen search start and the endpoint of its winning path. -/
theorem get_zero_of_firstAtOrAfter {re : Regex} (isr : re.IsSearchRegex)
    {s : String} {p a b : Pos s} {slots : Slots s} {n : Nat} (hn : 1 < n)
    (hit : firstAtOrAfter re.nfa.nodes re.nfa.start p = some (a, b, slots)) :
    ∃ le : a ≤ b, (⟨(slotsBuffer n slots).toArray⟩ : CapturedGroups s).get 0 = some ⟨s, a, b, le⟩ := by
  have anchored := (firstAtOrAfter_some_iff.mp hit).2.1
  rw [isr.nfa_eq] at anchored
  obtain ⟨groups, _, captures, _, _⟩ := firstAt_compile_captures_history anchored
  obtain ⟨h0, h1⟩ := firstAt_compile_group_zero isr.disj anchored
  use captures.le
  have h0n : 0 < n := by omega
  simp [CapturedGroups.get, getElem?_pos, h0n, hn, slotsBuffer, h0, h1,
    PosPlusOne.isValid_pos, PosPlusOne.pos_le_pos_iff, captures.le]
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

end Regex.IsSearchRegex

end
