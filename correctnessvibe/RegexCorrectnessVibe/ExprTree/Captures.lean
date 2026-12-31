module

public import RegexCorrectnessVibe.ExprTree.Basic
import all Regex.Data.Expr.Basic
public import RegexCorrectness.Data.Expr.Semantics.Captures

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)
set_option autoImplicit false

@[expose] public section

namespace Regex.Data

/-- The writes of a capture derivation in execution order. -/
def CaptureGroups.writes {s : String} : CaptureGroups s → List (Nat × Pos s)
  | .empty => []
  | .group tag p q inner => (2 * tag, p) :: (inner.writes ++ [(2 * tag + 1, q)])
  | .concat l r => l.writes ++ r.writes

namespace Expr.Ordered

variable {s : String}

theorem memBind {α β : Type} {t : Tree α} {k : α → Tree β} {y : β}
    (h : y ∈ (t.bind k).leaves) : ∃ x ∈ t.leaves, y ∈ (k x).leaves := by
  induction t with
  | fail => simp [Tree.bind, Tree.leaves] at h
  | done x => exact ⟨x, by simp [Tree.leaves], h⟩
  | fork l r il ir =>
    simp only [Tree.bind, Tree.leaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, m, n⟩ := il h
      exact ⟨x, List.mem_append_left _ m, n⟩
    · obtain ⟨x, m, n⟩ := ir h
      exact ⟨x, List.mem_append_right _ m, n⟩

theorem memChoice {x : Hit s} {g a b} (h : x ∈ (choice g a b).leaves) :
    x ∈ a.leaves ∨ x ∈ b.leaves := by
  cases g <;> simp [choice, Tree.leaves, or_comm] at h ⊢ <;> exact h

/-- Each successful evaluator leaf has a derivation with the same ordered writes. -/
def Sound (a : Expr) (f : Meaning s) := ∀ p m x, x ∈ (f p m).leaves →
  ∃ c, Expr.Captures p x.stop c a ∧ x.writes = c.writes

/-- The loop tail appends the writes of zero or more additional iterations. -/
theorem tailSound {a : Expr} {f : Meaning s} (ih : Sound a f) (g : Bool) (x z : Hit s)
    (h : z ∈ (evalLoopTail g f x).leaves) :
    ∃ c, Expr.Captures x.stop z.stop c (.loop false g a) ∧ z.writes = x.writes ++ c.writes := by
  rw [evalLoopTail] at h
  rcases memChoice h with h | h
  · split at h
    · simp [Tree.leaves] at h
    · obtain ⟨y, hy, hz⟩ := memBind h
      split at hz
      · obtain ⟨c, hc, wc⟩ := ih _ _ _ hy
        obtain ⟨d, hd, wd⟩ := tailSound ih g {y with writes := x.writes ++ y.writes} z hz
        exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, wc] using wd⟩
      · simp [Tree.leaves] at hz
  · simp [Tree.leaves] at h
    subst z; exact ⟨_, .loopEpsilon, by simp [CaptureGroups.writes]⟩
termination_by x.stop
decreasing_by assumption

/-- Soundness holds even when evaluation starts with a last-read mark. -/
theorem sound (e : Expr) : Sound (s := s) e (eval e) := by
  induction e with
  | empty =>
    intro p m z h
    simp [eval, Tree.leaves] at h
  | epsilon =>
    intro p m z h
    simp [eval, Tree.leaves] at h; subst z; exact ⟨_, .epsilon, rfl⟩
  | anchor a =>
    intro p m z h
    simp only [eval] at h; split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .anchor (by assumption), rfl⟩
  | char c =>
    intro p m z h
    simp only [eval, atom] at h; split at h <;> simp [Tree.leaves] at h
    split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .char (by assumption) (by assumption), rfl⟩
  | classes cs =>
    intro p m z h
    simp only [eval, atom] at h; split at h <;> simp [Tree.leaves] at h
    split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .sparse (by assumption) (by assumption), rfl⟩
  | group tag a ih =>
    intro p m z h
    simp only [eval] at h
    obtain ⟨x, hx, hz⟩ := memBind h
    split at hz <;> simp [Tree.leaves] at hz
    subst z
    obtain ⟨c, hc, w⟩ := ih _ _ _ hx
    exact ⟨_, .group hc, by simp [CaptureGroups.writes, w]⟩
  | alternate a b ia ib =>
    intro p m z h
    simp only [eval, Tree.leaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, hx, hz⟩ := memBind h
      simp [Tree.leaves] at hz; subst z
      obtain ⟨c, hc, w⟩ := ia _ _ _ hx
      exact ⟨_, .alternateLeft hc, w⟩
    · obtain ⟨x, hx, hz⟩ := memBind h
      simp [Tree.leaves] at hz; subst z
      obtain ⟨c, hc, w⟩ := ib _ _ _ hx
      exact ⟨_, .alternateRight hc, w⟩
  | concat a b ia ib =>
    intro p m z h
    simp only [eval] at h
    obtain ⟨x, hx, hz⟩ := memBind h
    split at hz
    · simp [Tree.leaves] at hz
    obtain ⟨y, hy, hz⟩ := memBind hz
    simp [Tree.leaves] at hz; subst z
    obtain ⟨c, hc, w⟩ := ia _ _ _ hx
    obtain ⟨d, hd, v⟩ := ib _ _ _ hy
    exact ⟨_, .concat hc hd, by simp [CaptureGroups.writes, w, v]⟩
  | loop req g a ih =>
    intro p m z h
    simp only [eval] at h
    split at h
    · simp [Tree.leaves] at h
    split at h
    · obtain ⟨x, hx, hz⟩ := memBind h
      split at hz
      · simp [Tree.leaves] at hz
      obtain ⟨c, hc, w⟩ := ih _ _ _ hx
      obtain ⟨d, hd, v⟩ := tailSound ih g x z hz
      exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, w] using v⟩
    · rcases memChoice h with h | h
      · obtain ⟨x, hx, hz⟩ := memBind h
        split at hz
        · simp [Tree.leaves] at hz
        obtain ⟨c, hc, w⟩ := ih _ _ _ hx
        obtain ⟨d, hd, v⟩ := tailSound ih g x z hz
        exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, w] using v⟩
      · simp [Tree.leaves] at h
        subst z; cases req
        · exact ⟨_, .loopEpsilon, rfl⟩
        · contradiction

/-- Each raw leaf has a capture derivation with the same endpoint and exact ordered writes. -/
theorem captures_of_mem_leaves {s : String} {e : Expr} {p q : s.Pos} {writes : Writes s}
    (hit : (q, writes) ∈ (tree e p).leaves) :
    ∃ groups, e.Captures p q groups ∧ writes = groups.writes := by
  obtain ⟨x, hx, he⟩ := memBind hit
  simp [Tree.leaves] at he
  obtain ⟨rfl, rfl⟩ := he
  exact sound e p none x hx

private theorem captures_mustConsume {e : Expr} {p q : s.Pos} {groups : CaptureGroups s}
    (cap : e.Captures p q groups) (h : e.mustConsume = true) : p < q := by
  induction cap with
  | char | sparse => exact Pos.lt_next
  | epsilon | anchor | loopEpsilon => simp [Expr.mustConsume] at h
  | group _ ih => exact ih h
  | alternateLeft _ ih => exact ih (Bool.and_eq_true_iff.mp h).1
  | alternateRight _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | concat l r il ir =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Pos.lt_of_lt_of_le (il h) r.le
    · exact Nat.lt_of_le_of_lt l.le (ir h)
  | loopConcat _ tail ih _ =>
    exact Pos.lt_of_lt_of_le (ih (Bool.and_eq_true_iff.mp h).2) tail.le

/-- A successful evaluation of a must-consume expression advances the position. -/
theorem eval_mustConsume : ∀ {e : Expr}, e.mustConsume = true →
    ∀ (p : s.Pos) m x, x ∈ (eval e p m).leaves → p < x.stop := by
  intro e h p m x hx
  obtain ⟨_, cap, _⟩ := sound e p m x hx
  exact captures_mustConsume cap h

end Expr.Ordered

end Regex.Data

end