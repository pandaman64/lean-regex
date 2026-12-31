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

private theorem leaves_bind {α β : Type} (t : Tree α) (k : α → Tree β) :
    (t.bind k).leaves = t.leaves.flatMap (fun x => (k x).leaves) := by
  induction t <;> simp [Tree.bind, Tree.leaves, List.flatMap_append, *]

theorem mem_bind_iff {α β : Type} {t : Tree α} {k : α → Tree β} {y : β} :
    y ∈ (t.bind k).leaves ↔ ∃ x ∈ t.leaves, y ∈ (k x).leaves := by
  rw [leaves_bind, List.mem_flatMap]

theorem memBind {α β : Type} {t : Tree α} {k : α → Tree β} {y : β}
    (h : y ∈ (t.bind k).leaves) : ∃ x ∈ t.leaves, y ∈ (k x).leaves := mem_bind_iff.mp h

theorem memChoice {x : Hit s} {g a b} (h : x ∈ (choice g a b).leaves) :
    x ∈ a.leaves ∨ x ∈ b.leaves := by
  cases g <;> simp [choice, Tree.leaves, or_comm] at h ⊢ <;> exact h

/-- Each successful evaluator leaf has a derivation with the same ordered writes. -/
def Sound (a : Expr) (f : Meaning s) := ∀ p m x, x ∈ (f p m).leaves →
  ∃ c, Expr.Captures p x.stop c a ∧ x.writes = c.writes

private theorem tailSoundOf {a : Expr} {f : Meaning s} {P : Hit s → Prop}
    (step : ∀ x y m, P x → y ∈ (f x.stop m).leaves → x.stop < y.stop →
      ∃ c, Expr.Captures x.stop y.stop c a ∧ y.writes = c.writes ∧
        P {y with writes := x.writes ++ y.writes})
    (g : Bool) (x z : Hit s) (hx : P x)
    (h : z ∈ (evalLoopTail g f x).leaves) :
    ∃ c, Expr.Captures x.stop z.stop c (.loop false g a) ∧ z.writes = x.writes ++ c.writes ∧ P z := by
  rw [evalLoopTail] at h
  rcases memChoice h with h | h
  · split at h
    · simp [Tree.leaves] at h
    · obtain ⟨y, hy, hz⟩ := memBind h
      split at hz
      · rename_i hlt
        obtain ⟨c, hc, wc, py⟩ := step x y _ hx hy hlt
        obtain ⟨d, hd, wd, pz⟩ := tailSoundOf step g _ z py hz
        exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, wc] using wd, pz⟩
      · simp [Tree.leaves] at hz
  · simp [Tree.leaves] at h
    subst z; exact ⟨_, .loopEpsilon, by simp [CaptureGroups.writes], hx⟩
termination_by x.stop
decreasing_by assumption

/-- The loop tail appends the writes of zero or more additional iterations. -/
theorem tailSound {a : Expr} {f : Meaning s} (ih : Sound a f) (g : Bool) (x z : Hit s)
    (h : z ∈ (evalLoopTail g f x).leaves) :
    ∃ c, Expr.Captures x.stop z.stop c (.loop false g a) ∧ z.writes = x.writes ++ c.writes := by
  obtain ⟨c, hc, hw, _⟩ := tailSoundOf (P := fun _ => True)
    (fun x y m _ hy _ => (ih x.stop m y hy).elim fun c h => ⟨c, h.1, h.2, trivial⟩)
    g x z trivial h
  exact ⟨c, hc, hw⟩

private def SoundWithMark (a : Expr) (f : Meaning s) := ∀ p m x, x ∈ (f p m).leaves →
  ∃ c, Expr.Captures p x.stop c a ∧ x.writes = c.writes ∧ (x.last = none ↔ x.stop = p)

private theorem tailSoundWithMark {a : Expr} {f : Meaning s} (ih : SoundWithMark a f)
    (g : Bool) (x z : Hit s) {p : s.Pos}
    (hp : p ≤ x.stop) (hm : x.last = none ↔ x.stop = p)
    (h : z ∈ (evalLoopTail g f x).leaves) :
    ∃ c, Expr.Captures x.stop z.stop c (.loop false g a) ∧ z.writes = x.writes ++ c.writes ∧
      (z.last = none ↔ z.stop = p) := by
  obtain ⟨c, hc, hw, _, hz⟩ := tailSoundOf
    (P := fun u => p ≤ u.stop ∧ (u.last = none ↔ u.stop = p)) (by
      intro u y m hu hy hlt
      obtain ⟨c, hc, hw, hm⟩ := ih _ _ _ hy
      have hpy := Nat.lt_of_le_of_lt hu.1 hlt
      exact ⟨c, hc, hw, Pos.le_of_lt hpy, iff_of_false
        (fun h => (Pos.ne_of_lt hlt) (hm.mp h).symm) (Ne.symm (Pos.ne_of_lt hpy))⟩)
    g x z ⟨hp, hm⟩ h
  exact ⟨c, hc, hw, hz⟩

private theorem soundWithMark (e : Expr) : SoundWithMark (s := s) e (eval e) := by
  induction e with
  | empty =>
    intro p m z h
    simp [eval, Tree.leaves] at h
  | epsilon =>
    intro p m z h
    simp [eval, Tree.leaves] at h; subst z; exact ⟨_, .epsilon, rfl, by simp⟩
  | anchor a =>
    intro p m z h
    simp only [eval] at h; split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .anchor (by assumption), rfl, by simp⟩
  | char c =>
    intro p m z h
    simp only [eval, atom] at h; split at h <;> simp [Tree.leaves] at h
    split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .char (by assumption) (by assumption), rfl, by
      simp [Ne.symm (Pos.ne_of_lt Pos.lt_next)]⟩
  | classes cs =>
    intro p m z h
    simp only [eval, atom] at h; split at h <;> simp [Tree.leaves] at h
    split at h <;> simp [Tree.leaves] at h
    subst z
    exact ⟨_, .sparse (by assumption) (by assumption), rfl, by
      simp [Ne.symm (Pos.ne_of_lt Pos.lt_next)]⟩
  | group tag a ih =>
    intro p m z h
    simp only [eval] at h
    obtain ⟨x, hx, hz⟩ := memBind h
    split at hz <;> simp [Tree.leaves] at hz
    subst z
    obtain ⟨c, hc, w, mc⟩ := ih _ _ _ hx
    exact ⟨_, .group hc, by simp [CaptureGroups.writes, w], mc⟩
  | alternate a b ia ib =>
    intro p m z h
    simp only [eval, Tree.leaves, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨x, hx, hz⟩ := memBind h
      simp [Tree.leaves] at hz; subst z
      obtain ⟨c, hc, w, mc⟩ := ia _ _ _ hx
      exact ⟨_, .alternateLeft hc, w, by simpa using mc⟩
    · obtain ⟨x, hx, hz⟩ := memBind h
      simp [Tree.leaves] at hz; subst z
      obtain ⟨c, hc, w, mc⟩ := ib _ _ _ hx
      exact ⟨_, .alternateRight hc, w, by simpa using mc⟩
  | concat a b ia ib =>
    intro p m z h
    simp only [eval] at h
    obtain ⟨x, hx, hz⟩ := memBind h
    split at hz
    · simp [Tree.leaves] at hz
    obtain ⟨y, hy, hz⟩ := memBind hz
    simp [Tree.leaves] at hz; subst z
    obtain ⟨c, hc, w, mc⟩ := ia _ _ _ hx
    obtain ⟨d, hd, v, md⟩ := ib _ _ _ hy
    refine ⟨_, .concat hc hd, by simp [CaptureGroups.writes, w, v], ?_⟩
    have stops : y.stop = p ↔ y.stop = x.stop ∧ x.stop = p := by
      refine ⟨fun h => ?_, fun h => h.1.trans h.2⟩
      have eq : x.stop = p := Pos.ext (Pos.Raw.ext (Nat.le_antisymm (h ▸ hd.le) hc.le))
      exact ⟨h.trans eq.symm, eq⟩
    simp only [stops, ← mc, ← md]
    cases y.last <;> cases x.last <;> simp
  | loop req g a ih =>
    intro p m z h
    simp only [eval] at h
    split at h
    · simp [Tree.leaves] at h
    split at h
    · obtain ⟨x, hx, hz⟩ := memBind h
      split at hz
      · simp [Tree.leaves] at hz
      obtain ⟨c, hc, w, mc⟩ := ih _ _ _ hx
      obtain ⟨d, hd, v, md⟩ := tailSoundWithMark ih g x z hc.le mc hz
      exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, w] using v, md⟩
    · rcases memChoice h with h | h
      · obtain ⟨x, hx, hz⟩ := memBind h
        split at hz
        · simp [Tree.leaves] at hz
        obtain ⟨c, hc, w, mc⟩ := ih _ _ _ hx
        obtain ⟨d, hd, v, md⟩ := tailSoundWithMark ih g x z hc.le mc hz
        exact ⟨_, .loopConcat hc hd, by simpa [CaptureGroups.writes, w] using v, md⟩
      · simp [Tree.leaves] at h
        subst z; cases req
        · exact ⟨_, .loopEpsilon, rfl, by simp⟩
        · contradiction

/-- Soundness holds even when evaluation starts with a last-read mark. -/
theorem sound (e : Expr) : Sound (s := s) e (eval e) := by
  intro p m x hx
  obtain ⟨c, hc, hw, _⟩ := soundWithMark e p m x hx
  exact ⟨c, hc, hw⟩

theorem last_eq_none {e : Expr} {p : s.Pos} {m : Mark} {x : Hit s}
    (h : x ∈ (eval e p m).leaves) : x.last = none ↔ x.stop = p :=
  (soundWithMark e p m x h).elim fun _ hx => hx.2.2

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