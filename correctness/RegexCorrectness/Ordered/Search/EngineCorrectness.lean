module

public import RegexCorrectness.Ordered.Search.Engine
import all Regex.Backtracker.Basic
import all Regex.VM.Basic

open Regex (NFA BufferStrategy)
open Regex.Data (Expr CaptureGroups)
open Regex.Strategy (EquivMaterializedUpdate materializeRegexGroups)
open RegexCorrectness.Spec (SearchProblem)
open String (Pos)

public section

namespace Regex.Backtracker

theorem captureNext_soundness {s : String} {e : Expr} {bufferSize : Nat} {pos : Pos s} {matchedB}
  (disj : e.Disjoint)
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .some matchedB) :
  ∃ (pos' pos'' : Pos s) (groups : CaptureGroups s),
    pos ≤ pos' ∧
    e.Captures pos' pos'' groups ∧
    EquivMaterializedUpdate (materializeRegexGroups groups) matchedB := by
  change captureNextBuf (NFA.compile e) NFA.compile_wf bufferSize pos = some matchedB at hresB
  rw [captureNextBuf_eq_ordered] at hresB
  exact Expr.Ordered.searchBuffer_soundness disj hresB

theorem captureNext_completeness {s e bufferSize pos}
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .none) :
  ¬∃ (pos' pos'' : Pos s) (groups : CaptureGroups s),
    pos ≤ pos' ∧
    e.Captures pos' pos'' groups := by
  change captureNextBuf (NFA.compile e) NFA.compile_wf bufferSize pos = none at hresB
  rw [captureNextBuf_eq_ordered] at hresB
  exact Expr.Ordered.searchBuffer_none_iff.mp hresB

theorem captureNext_completeness' {s e bufferSize pos}
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .none)
  (pos' pos'' : Pos s) (groups : CaptureGroups s) (le : pos ≤ pos') (c : e.Captures pos' pos'' groups) :
  False := by
  exact captureNext_completeness hresB ⟨pos', pos'', groups, le, c⟩

def decideSearchProblem {s : String} (e : Expr) (pos : Pos s) (disj : e.Disjoint) : Decidable (SearchProblem e pos) :=
  match hresB : captureNext (BufferStrategy s 0) (NFA.compile e) NFA.compile_wf pos with
  | .some _ => .isTrue <|
    have ⟨pos', pos'', groups, le, c, _⟩ := captureNext_soundness disj hresB
    ⟨pos', pos'', groups, le, c⟩
  | .none => .isFalse (captureNext_completeness hresB)

end Regex.Backtracker

namespace Regex.VM

theorem captureNext_soundness {s e bufferSize pos matchedB}
  (disj : e.Disjoint)
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .some matchedB) :
  ∃ pos' pos'' groups,
    pos ≤ pos' ∧
    e.Captures pos' pos'' groups ∧
    EquivMaterializedUpdate (materializeRegexGroups groups) matchedB := by
  change captureNextBuf (NFA.compile e) NFA.compile_wf bufferSize pos = some matchedB at hresB
  rw [captureNextBuf_eq_ordered] at hresB
  exact Expr.Ordered.searchBuffer_soundness disj hresB

theorem captureNext_completeness {s e bufferSize pos}
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .none) :
  ¬∃ pos' pos'' groups,
    pos ≤ pos' ∧
    e.Captures pos' pos'' groups := by
  change captureNextBuf (NFA.compile e) NFA.compile_wf bufferSize pos = none at hresB
  rw [captureNextBuf_eq_ordered] at hresB
  exact Expr.Ordered.searchBuffer_none_iff.mp hresB

theorem captureNext_completeness' {s e bufferSize pos}
  (hresB : captureNext (BufferStrategy s bufferSize) (NFA.compile e) NFA.compile_wf pos = .none)
  (pos' pos'' : Pos s) (groups : CaptureGroups s) (le : pos ≤ pos') (c : e.Captures pos' pos'' groups) :
  False := by
  exact captureNext_completeness hresB ⟨pos', pos'', groups, le, c⟩

def decideSearchProblem {s : String} (e : Expr) (pos : Pos s) (disj : e.Disjoint) : Decidable (SearchProblem e pos) :=
  match hresB : captureNext (BufferStrategy s 0) (NFA.compile e) NFA.compile_wf pos with
  | .some _ => .isTrue <|
    have ⟨pos', pos'', groups, le, c, _⟩ := captureNext_soundness disj hresB
    ⟨pos', pos'', groups, le, c⟩
  | .none => .isFalse (captureNext_completeness hresB)

end Regex.VM

end
