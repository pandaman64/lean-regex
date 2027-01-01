module

public import RegexCorrectness.Ordered.Search.Capture
public import RegexCorrectness.Ordered.ExprTree.Iterator
import all RegexCorrectness.Ordered.ExprTree.Iterator
import all Regex.Regex.Basic
import all Regex.Regex.Captures
import all Regex.Regex.Matches
import all Regex.Regex.Utilities
import all RegexCorrectness.Regex.IsSearchRegex
import all Regex.Data.String
import all RegexCorrectness.Ordered.Backtracking.Slots

public section

namespace Regex.Data.Expr.Ordered

open Regex.NFA.Semantics.Backtracking (historySlots)

def SearchHit.toCapturedGroups {s : String} (n : Nat) (h : SearchHit s) : CapturedGroups s :=
  ⟨(Regex.Strategy.slotsBuffer n (historySlots h.writes)).toArray⟩

end Regex.Data.Expr.Ordered

namespace Regex.IsSearchRegex

open String (Pos PosPlusOne Slice)
open Regex.Data (Expr)
open Regex.NFA.Semantics.Backtracking (historySlots firstAtOrAfter)
open Regex.Strategy (slotsBuffer)

variable {re : Regex} (isr : re.IsSearchRegex) {s : String}

private theorem captureNextBuf_eq_firstHit (n : Nat) (p : Pos s) :
    re.captureNextBuf n p = (Expr.Ordered.firstHit isr.expr p).map
      (fun h => slotsBuffer n (historySlots h.writes)) := by
  rw [isr.captureNextBuf_eq_ordered, ← Expr.Ordered.firstHit_project, Option.map_map]
  rfl

private theorem get_zero_of_ordered_first (p : Pos s) (n : Nat) (hn : 1 < n)
    {hit : Expr.Ordered.SearchHit s} (h : Expr.Ordered.firstHit isr.expr p = some hit) :
    (hit.toCapturedGroups n).get 0 = some hit.toSlice := by
  have hnfa : firstAtOrAfter re.nfa.nodes re.nfa.start p =
      some (hit.start, hit.stop, historySlots hit.writes) := by
    rw [isr.nfa_eq, ← Expr.Ordered.firstAtOrAfter_compile_eq, ← Expr.Ordered.firstHit_project, h]
    rfl
  obtain ⟨_, hz⟩ := isr.get_zero_of_firstAtOrAfter hn hnfa
  exact hz

/-- Search using the two group-zero slots returns the interval of the Expr hit. -/
theorem searchNext_eq_ordered (p : Pos s) :
    re.searchNext p = (Expr.Ordered.firstHit isr.expr p).map Expr.Ordered.SearchHit.toSlice := by
  unfold Regex.searchNext
  rw [isr.captureNextBuf_eq_firstHit]
  cases h : Expr.Ordered.firstHit isr.expr p with
  | none => rfl
  | some hit =>
    have hz := isr.get_zero_of_ordered_first p 2 (by decide) h
    simpa [Expr.Ordered.SearchHit.toCapturedGroups, CapturedGroups.get, getElem?_pos] using hz

theorem matches_next_eq_ordered (p : PosPlusOne s) :
    (⟨re, p⟩ : Matches s).next? = (Expr.Ordered.next? isr.expr p).map
      (fun (hit, q) => (hit.toSlice, ⟨re, q⟩)) := by
  unfold Matches.next? Expr.Ordered.next?
  split
  · rename_i valid
    have hp := isr.searchNext_eq_ordered (p.asPos valid)
    cases hit : Expr.Ordered.firstHit isr.expr (p.asPos valid) with
    | none =>
      simp only [hit, Option.map_none] at hp
      simp only [Option.map_none]
      split
      · rfl
      · rename_i h
        rw [hp] at h
        contradiction
    | some result =>
      simp only [hit, Option.map_some] at hp
      simp only [Option.map_some]
      split
      · rename_i h
        rw [hp] at h
        contradiction
      · rename_i slice h
        have eq := Option.some.inj (hp.symm.trans h)
        subst slice
        simp only [Expr.Ordered.advance, Expr.Ordered.SearchHit.toSlice]
        split <;> rfl
  · rfl

theorem captures_next_eq_ordered (p : PosPlusOne s) :
    (⟨re, p⟩ : Captures s).next? = (Expr.Ordered.next? isr.expr p).map
      (fun (hit, q) => (hit.toCapturedGroups (re.maxTag + 1), ⟨re, q⟩)) := by
  have hn : 1 < re.maxTag + 1 := by have := isr.le_maxTag; omega
  unfold Captures.next? Expr.Ordered.next?
  split
  · rename_i valid
    rw [isr.captureNextBuf_eq_firstHit]
    cases hit : Expr.Ordered.firstHit isr.expr (p.asPos valid) with
    | none => rfl
    | some result =>
      have hz := isr.get_zero_of_ordered_first (p.asPos valid) _ hn hit
      simp only [Option.map_some]
      split
      · rename_i h
        change (result.toCapturedGroups _).get 0 = none at h
        rw [hz] at h
        contradiction
      · rename_i slice h
        change (result.toCapturedGroups _).get 0 = some slice at h
        have eq := Option.some.inj (hz.symm.trans h)
        subst slice
        simp only [Expr.Ordered.advance, Expr.Ordered.SearchHit.toSlice]
        split <;> rfl
  · rfl

theorem find_eq_ordered (s : String) :
    re.find s = (Expr.Ordered.firstHit isr.expr s.startPos).map Expr.Ordered.SearchHit.toSlice := by
  rw [Regex.find, Regex.matches, isr.matches_next_eq_ordered]
  simp [Expr.Ordered.next?, String.startPosPlusOne, PosPlusOne.isValid_pos, Option.map_map]
  rfl

private theorem findAll_go_eq_ordered (p : PosPlusOne s) (acc : Array Slice) :
    Regex.findAll.go s (⟨re, p⟩ : Matches s) acc =
      acc ++ ((Expr.Ordered.all isr.expr p).map Expr.Ordered.SearchHit.toSlice).toArray := by
  rw [Regex.findAll.go, Expr.Ordered.all]
  have runtime := isr.matches_next_eq_ordered p
  cases step : Expr.Ordered.next? isr.expr p with
  | none =>
    simp only [step, Option.map_none] at runtime
    split
    · rename_i h
      rw [runtime] at h
      contradiction
    · simp
  | some result =>
    obtain ⟨hit, q⟩ := result
    simp only [step, Option.map_some] at runtime
    split
    · rename_i value it h
      have eq := Option.some.inj (runtime.symm.trans h)
      cases eq
      rw [findAll_go_eq_ordered q]
      simp [Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
    · rename_i h
      rw [runtime] at h
      contradiction
termination_by p
decreasing_by exact Expr.Ordered.lt_of_next?_some step

private theorem captureAll_go_eq_ordered (p : PosPlusOne s) (acc : Array (CapturedGroups s)) :
    Regex.captureAll.go s (⟨re, p⟩ : Captures s) acc =
      acc ++ ((Expr.Ordered.all isr.expr p).map
        (Expr.Ordered.SearchHit.toCapturedGroups (re.maxTag + 1))).toArray := by
  rw [Regex.captureAll.go, Expr.Ordered.all]
  have runtime := isr.captures_next_eq_ordered p
  cases step : Expr.Ordered.next? isr.expr p with
  | none =>
    simp only [step, Option.map_none] at runtime
    split
    · rename_i h
      rw [runtime] at h
      contradiction
    · simp
  | some result =>
    obtain ⟨hit, q⟩ := result
    simp only [step, Option.map_some] at runtime
    split
    · rename_i value it h
      have eq := Option.some.inj (runtime.symm.trans h)
      cases eq
      rw [captureAll_go_eq_ordered q]
      simp [Array.push_eq_append, Array.append_assoc, -Array.append_singleton]
    · rename_i h
      rw [runtime] at h
      contradiction
termination_by p
decreasing_by exact Expr.Ordered.lt_of_next?_some step

theorem findAll_eq_ordered (s : String) :
    re.findAll s = ((Expr.Ordered.all isr.expr s.startPosPlusOne).map
      Expr.Ordered.SearchHit.toSlice).toArray := by
  simpa [Regex.findAll, Regex.matches] using isr.findAll_go_eq_ordered s.startPosPlusOne #[]

theorem captureAll_eq_ordered (s : String) :
    re.captureAll s = ((Expr.Ordered.all isr.expr s.startPosPlusOne).map
      (Expr.Ordered.SearchHit.toCapturedGroups (re.maxTag + 1))).toArray := by
  simpa [Regex.captureAll, Regex.captures] using isr.captureAll_go_eq_ordered s.startPosPlusOne #[]

end Regex.IsSearchRegex