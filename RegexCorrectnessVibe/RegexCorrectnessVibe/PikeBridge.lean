module

public import RegexCorrectnessVibe.PikeBridge.Driver
public import RegexCorrectnessVibe.RepeatTreeEq

/-!
# Fixed regex correctness and observables

Transfer the generic NFA theorem using `Fixed.graph_eq_compile`, then
project its complete result to the observation API.
-/

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

open Regex (HistoryStrategy)

/-- Exact priority, endpoint and all capture slots, at any fixed start. -/
theorem fixed_captureAnchoredWithEnd_eq_first {s : String} (e : Expr.Fixed.Term) (p : Pos s) :
    (Regex.VM.captureAnchoredWithEnd (HistoryStrategy s) (Expr.Fixed.compile e)
        (Expr.Fixed.compile_wf e) p).map (fun x => (x.1, historySlots x.2)) =
      (Expr.Fixed.searchTree e p).first := by
  rw [captureAnchoredWithEnd_eq_explore]
  unfold Expr.Fixed.searchTree
  rw [Expr.Fixed.graph_eq_compile]
  congr 1
  apply explore_stable _ _ (by simp) (by simp)
  · exact Nat.le_refl _
  · simp [budget, Nat.add_mul, Nat.add_assoc]

/-- EOF specialization, stated using the original endpoint-free driver. -/
theorem fixed_captureAnchored_end_eq_first {s : String} (e : Expr.Fixed.Term) :
    (Expr.Fixed.searchTree e s.endPos).first =
      ((Regex.VM.captureAnchored (HistoryStrategy s) (Expr.Fixed.compile e)
        (Expr.Fixed.compile_wf e) s.endPos).map fun h => (s.endPos, historySlots h)) := by
  have h := fixed_captureAnchoredWithEnd_eq_first e s.endPos
  rw [Regex.VM.captureAnchoredWithEnd_at_end] at h
  rw [← h]
  cases Regex.VM.captureAnchored (HistoryStrategy s) (Expr.Fixed.compile e) (Expr.Fixed.compile_wf e)
    s.endPos <;> rfl

/-- Compatibility with the earlier split-free statement. -/
theorem fixed_captureAnchored_end_eq_first_of_noChoice {s : String} (e : Expr.Fixed.Term)
    (_noChoice : ∀ (i l r : Nat), (Expr.Fixed.graph e).code[i]? ≠ some (.choice l r)) :
    (Expr.Fixed.searchTree e s.endPos).first =
      ((Regex.VM.captureAnchored (HistoryStrategy s) (Expr.Fixed.compile e)
        (Expr.Fixed.compile_wf e) s.endPos).map fun h => (s.endPos, historySlots h)) :=
  fixed_captureAnchored_end_eq_first e

end Regex.Data.Expr.Ordered

namespace Regex.Data.Expr.Fixed

/-- The observation API using the endpoint-tracking driver directly,
without inserting a synthetic capture group into the compiled pattern. -/
def observeVMWithEnd {s : String} (e : Term) (p : Pos s) (tags : List Nat) : Linden.Observation :=
  observeResult ((Regex.VM.captureAnchoredWithEnd (HistoryStrategy s) (compile e) (compile_wf e) p).map
    (fun x => (x.1, Ordered.historySlots x.2))) tags

/-- Observable equality for any supplied start and capture tags. -/
theorem observeVMWithEnd_eq_observe {s : String} (e : Term) (p : Pos s) (tags : List Nat) :
    observeVMWithEnd e p tags = observe e p tags := by
  unfold observeVMWithEnd observe
  rw [Ordered.fixed_captureAnchoredWithEnd_eq_first]

end Regex.Data.Expr.Fixed

end