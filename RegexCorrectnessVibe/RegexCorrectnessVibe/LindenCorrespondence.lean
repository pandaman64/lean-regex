module

import all Regex.Data.Expr
public import RegexCorrectnessVibe.Linden
public import RegexCorrectness.Data.Expr.Semantics.Backtracking
public import RegexCorrectness.Spec
import Init.Data.String.Lemmas.Order

open String (Pos)

public section

namespace Regex.Data.Expr.Linden

namespace Tree

variable {α β : Type}

@[simp] theorem mem_bind {t : Tree α} {k : α → Tree β} {b : β} :
    b ∈ (t.bind k).leaves ↔ ∃ a ∈ t.leaves, b ∈ (k a).leaves := by
  induction t with
  | fail => simp [bind, leaves]
  | done a => simp [bind, leaves]
  | fork l r ihl ihr =>
    simp only [bind, leaves, List.mem_append, ihl, ihr]
    constructor
    · rintro (⟨a, h, hb⟩ | ⟨a, h, hb⟩)
      · exact ⟨a, .inl h, hb⟩
      · exact ⟨a, .inr h, hb⟩
    · rintro ⟨a, h | h, hb⟩
      · exact .inl ⟨a, h, hb⟩
      · exact .inr ⟨a, h, hb⟩

@[simp] theorem mem_if_fail {P : Prop} [Decidable P] {t : Tree α} {a : α} :
    a ∈ (if P then t else .fail).leaves ↔ P ∧ a ∈ t.leaves := by
  by_cases h : P <;> simp [h, leaves]

theorem first_eq_head {t : Tree α} : t.first = t.leaves.head? := by
  induction t with
  | fail => rfl
  | done => rfl
  | fork l r ihl ihr =>
    simp only [first, leaves, ihl, ihr]
    cases l.leaves <;> rfl

end Tree

variable {s : String}

/-- Projecting a leaf forgets priority and resets, not the ordered capture history. -/
def Projects (t : Tree (Result s)) (q : Pos s) (groups : CaptureGroups s) : Prop :=
  ∃ tr, (q, tr) ∈ t.leaves ∧ tr.history = groups

private theorem repeat_succ_mem {e : Expr} {run : Pos s → Tree (Result s)} {greedy : Bool}
    {n : Nat} {p q : Pos s} {tr : Trace s} :
    (q, tr) ∈ (repeatTree e run greedy (n + 1) p).leaves ↔
      (q = p ∧ tr = .empty) ∨
      ∃ mid left right, (mid, left) ∈ (run p).leaves ∧ p < mid ∧
        (q, right) ∈ (repeatTree e run greedy n mid).leaves ∧ tr = .iter e left right := by
  cases greedy <;>
    simp [repeatTree, Tree.leaves, Prod.exists, or_comm, and_left_comm]

private theorem repeat_mono {e : Expr} {run : Pos s → Tree (Result s)} {greedy : Bool}
    {n m : Nat} (le : n ≤ m) {p q : Pos s} {tr : Trace s} :
    (q, tr) ∈ (repeatTree e run greedy n p).leaves → (q, tr) ∈ (repeatTree e run greedy m p).leaves := by
  induction n generalizing m p tr with
  | zero =>
    intro h
    have hh : q = p ∧ tr = .empty := by simpa [repeatTree, Tree.leaves] using h
    cases m with
    | zero => exact h
    | succ m => exact repeat_succ_mem.mpr (.inl hh)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro h
      rcases repeat_succ_mem.mp h with stop | ⟨mid, l, r, hl, hp, hr, he⟩
      · exact repeat_succ_mem.mpr (.inl stop)
      · exact repeat_succ_mem.mpr (.inr ⟨mid, l, r, hl, hp, ih (m := m) (by omega) hr, he⟩)

private theorem repeat_sound {e : Expr} {run : Pos s → Tree (Result s)} {greedy : Bool}
    (body : ∀ {p q tr}, (q, tr) ∈ (run p).leaves → e.Captures p q tr.history)
    {n : Nat} {p q : Pos s} {tr : Trace s} (h : (q, tr) ∈ (repeatTree e run greedy n p).leaves) :
    (Expr.star greedy e).Captures p q tr.history := by
  induction n generalizing p q tr with
  | zero =>
    have he : q = p ∧ tr = .empty := by simpa [repeatTree, Tree.leaves] using h
    obtain ⟨rfl, rfl⟩ := he
    exact .starEpsilon
  | succ n ih =>
    rcases repeat_succ_mem.mp h with ⟨rfl, rfl⟩ | ⟨mid, l, r, hl, _, hr, rfl⟩
    · exact .starEpsilon
    · exact .starConcat (body hl) (ih hr)

/-- Every accepting leaf has a derivation in the original semantics, including
for stars with nullable bodies. The converse needs a hypothesis or a weaker observation. -/
theorem captures_of_leaf {e : Expr} {p q : Pos s} {tr : Trace s}
    (h : (q, tr) ∈ (tree e p).leaves) : e.Captures p q tr.history := by
  induction e generalizing p q tr with
  | empty => simp [tree, Tree.leaves] at h
  | epsilon =>
    obtain ⟨rfl, rfl⟩ : q = p ∧ tr = .empty := by simpa [tree, Tree.leaves] using h
    exact .epsilon
  | anchor a =>
    simp [tree, Tree.leaves] at h
    obtain ⟨ha, rfl, rfl⟩ := h
    exact .anchor ha
  | char c =>
    by_cases hp : p = s.endPos
    · simp [tree, hp, Tree.leaves] at h
    · obtain ⟨hc, rfl, rfl⟩ : p.get hp = c ∧ q = p.next hp ∧ tr = .empty := by
        simpa [tree, hp, Tree.leaves] using h
      exact .char hp hc
  | classes cs =>
    by_cases hp : p = s.endPos
    · simp [tree, hp, Tree.leaves] at h
    · obtain ⟨hc, rfl, rfl⟩ : p.get hp ∈ cs ∧ q = p.next hp ∧ tr = .empty := by
        simpa [tree, hp, Tree.leaves] using h
      exact .sparse hp hc
  | group tag e ih =>
    simp only [tree, Tree.mem_bind, Prod.exists, Tree.leaves, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨mid, inner, hi, rfl, rfl⟩ := h
    exact .group (ih hi)
  | alternate l r ihl ihr =>
    simp only [tree, Tree.leaves, List.mem_append] at h
    exact h.elim (fun h => .alternateLeft (ihl h)) (fun h => .alternateRight (ihr h))
  | concat l r ihl ihr =>
    simp only [tree, Tree.mem_bind, Prod.exists, Tree.leaves, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨mid, lt, hl, q', rt, hr, rfl, rfl⟩ := h
    exact .concat (ihl hl) (ihr hr)
  | star greedy e ih => exact repeat_sound (fun h => ih h) h

/-- On this haystack, each successful match of each star body consumes input. -/
def ProgressSafe (s : String) : Expr → Prop
  | .star _ e => (∀ {p q : Pos s} {g}, e.Captures p q g → p < q) ∧ ProgressSafe s e
  | .group _ e => ProgressSafe s e
  | .alternate l r | .concat l r => ProgressSafe s l ∧ ProgressSafe s r
  | _ => True

private theorem remaining_lt {p q : Pos s} (h : p < q) : remaining q < remaining p := by
  have h₁ : p.offset.byteIdx < q.offset.byteIdx := by simpa [Pos.lt_iff, Pos.Raw.lt_iff] using h
  have h₂ := Pos.byteIdx_offset_le_utf8ByteSize (p := q)
  unfold remaining
  omega

/-- If each star body makes progress, every original derivation has a leaf, with
exactly the same endpoint and capture history. -/
theorem leaf_of_captures {e : Expr} {p q : Pos s} {g : CaptureGroups s}
    (c : e.Captures p q g) (safe : ProgressSafe s e) : Projects (tree e p) q g := by
  induction c with
  | char hp hc => exact ⟨.empty, by simp [tree, hp, hc, Tree.leaves], rfl⟩
  | sparse hp hc => exact ⟨.empty, by simp [tree, hp, hc, Tree.leaves], rfl⟩
  | epsilon => exact ⟨.empty, by simp [tree, Tree.leaves], rfl⟩
  | anchor ha => exact ⟨.empty, by simp [tree, ha, Tree.leaves], rfl⟩
  | group _ ih =>
    obtain ⟨tr, ht, rfl⟩ := ih safe
    refine ⟨.group _ _ _ tr, ?_, rfl⟩
    simp only [tree, Tree.mem_bind]
    exact ⟨(_, tr), ht, by simp [Tree.leaves]⟩
  | alternateLeft _ ih =>
    obtain ⟨tr, ht, rfl⟩ := ih safe.1
    exact ⟨tr, List.mem_append_left _ ht, rfl⟩
  | alternateRight _ ih =>
    obtain ⟨tr, ht, rfl⟩ := ih safe.2
    exact ⟨tr, List.mem_append_right _ ht, rfl⟩
  | concat _ _ ihl ihr =>
    obtain ⟨l, hl, rfl⟩ := ihl safe.1
    obtain ⟨r, hr, rfl⟩ := ihr safe.2
    refine ⟨.concat l r, ?_, rfl⟩
    simp only [tree, Tree.mem_bind]
    exact ⟨(_, l), hl, (_, r), hr, by simp [Tree.leaves]⟩
  | @starEpsilon p greedy e =>
    refine ⟨.empty, ?_, rfl⟩
    rw [tree]
    cases hn : remaining p with
    | zero => simp [repeatTree, Tree.leaves]
    | succ n => exact repeat_succ_mem.mpr (.inl ⟨rfl, rfl⟩)
  | @starConcat p mid q g₁ g₂ greedy e body _ ihl ihr =>
    have hp : p < mid := safe.1 body
    have hlen := remaining_lt hp
    obtain ⟨l, hl, rfl⟩ := ihl safe.2
    obtain ⟨r, hr, rfl⟩ := ihr safe
    change (q, r) ∈ (repeatTree e (tree e) greedy (remaining mid) mid).leaves at hr
    refine ⟨.iter e l r, ?_, rfl⟩
    rw [tree]
    cases hn : remaining p with
    | zero => omega
    | succ n => exact repeat_succ_mem.mpr (.inr ⟨mid, l, r, hl, hp, repeat_mono (by omega) hr, rfl⟩)

theorem projects_iff_captures {e : Expr} {p q : Pos s} {g : CaptureGroups s}
    (safe : ProgressSafe s e) : Projects (tree e p) q g ↔ e.Captures p q g := by
  constructor
  · rintro ⟨tr, h, rfl⟩
    exact captures_of_leaf h
  · exact fun c => leaf_of_captures c safe

theorem endpoint_of_captures {e : Expr} {p q : Pos s} {g : CaptureGroups s}
    (c : e.Captures p q g) : ∃ tr, (q, tr) ∈ (tree e p).leaves := by
  induction c with
  | char hp hc => exact ⟨.empty, by simp [tree, hp, hc, Tree.leaves]⟩
  | sparse hp hc => exact ⟨.empty, by simp [tree, hp, hc, Tree.leaves]⟩
  | epsilon => exact ⟨.empty, by simp [tree, Tree.leaves]⟩
  | anchor ha => exact ⟨.empty, by simp [tree, ha, Tree.leaves]⟩
  | @group p q g tag e _ ih =>
    obtain ⟨tr, ht⟩ := ih
    refine ⟨.group tag p q tr, ?_⟩
    simp only [tree, Tree.mem_bind]
    exact ⟨(_, tr), ht, by simp [Tree.leaves]⟩
  | alternateLeft _ ih =>
    obtain ⟨tr, ht⟩ := ih
    exact ⟨tr, List.mem_append_left _ ht⟩
  | alternateRight _ ih =>
    obtain ⟨tr, ht⟩ := ih
    exact ⟨tr, List.mem_append_right _ ht⟩
  | concat _ _ ihl ihr =>
    obtain ⟨l, hl⟩ := ihl
    obtain ⟨r, hr⟩ := ihr
    refine ⟨.concat l r, ?_⟩
    simp only [tree, Tree.mem_bind]
    exact ⟨(_, l), hl, (_, r), hr, by simp [Tree.leaves]⟩
  | @starEpsilon p greedy e =>
    refine ⟨.empty, ?_⟩
    rw [tree]
    cases hn : remaining p with
    | zero => simp [repeatTree, Tree.leaves]
    | succ n => exact repeat_succ_mem.mpr (.inl ⟨rfl, rfl⟩)
  | @starConcat p mid q g₁ g₂ greedy e body _ ihl ihr =>
    by_cases eq : p = mid
    · subst mid
      exact ihr
    · have hp : p < mid := Std.lt_of_le_of_ne body.le eq
      have hlen := remaining_lt hp
      obtain ⟨l, hl⟩ := ihl
      obtain ⟨r, hr⟩ := ihr
      change (q, r) ∈ (repeatTree e (tree e) greedy (remaining mid) mid).leaves at hr
      refine ⟨.iter e l r, ?_⟩
      rw [tree]
      cases hn : remaining p with
      | zero => omega
      | succ n => exact repeat_succ_mem.mpr (.inr ⟨mid, l, r, hl, hp, repeat_mono (by omega) hr, rfl⟩)

/-- Even for nullable bodies, dropping empty iterations preserves all endpoints:
there are no backreferences in `Expr`, so captures cannot affect success. -/
theorem endpoints_iff_captures {e : Expr} {p q : Pos s} :
    (∃ tr, (q, tr) ∈ (tree e p).leaves) ↔ ∃ g, e.Captures p q g := by
  constructor
  · rintro ⟨tr, h⟩
    exact ⟨tr.history, captures_of_leaf h⟩
  · rintro ⟨g, h⟩
    exact endpoint_of_captures h

/-- The first result is sound for the original (unordered) relation. -/
theorem captures_of_first {e : Expr} {p q : Pos s} {tr : Trace s}
    (h : (tree e p).first = some (q, tr)) : e.Captures p q tr.history := by
  rw [Tree.first_eq_head] at h
  apply captures_of_leaf
  cases hs : (tree e p).leaves with
  | nil => simp [hs] at h
  | cons a rest =>
    simp [hs] at h
    simp [h]

/-- The original unanchored search problem is precisely existence of an
accepting leaf at some allowed start position. This does not specify which
start or leaf a VM returns. -/
theorem exists_leaf_iff_searchProblem (e : Expr) (start : Pos s) :
    (∃ (p q : Pos s) (tr : Trace s), start ≤ p ∧ (q, tr) ∈ (tree e p).leaves) ↔
      RegexCorrectness.Spec.SearchProblem e start := by
  constructor
  · rintro ⟨p, q, tr, hp, h⟩
    exact ⟨p, q, tr.history, hp, captures_of_leaf h⟩
  · rintro ⟨p, q, g, hp, h⟩
    obtain ⟨tr, ht⟩ := endpoint_of_captures h
    exact ⟨p, q, tr, hp, ht⟩

theorem apply_keep_eq_addCaptures (tr : Trace s) (gs : GroupMap s) :
    tr.apply false gs = gs.addCaptures tr.history := by
  induction tr generalizing gs <;> simp [Trace.apply, Trace.history, GroupMap.addCaptures, *]

/-- An extensional bridge to the previous port, when it has a valid tree.
This says nothing about equality of tree shapes or list order. -/
theorem keep_iff_old_mem {e : Expr} {p q : Pos s} {gs : GroupMap s}
    {t : BacktrackingTree} (valid : t.IsValid [.expr e] p .empty)
    (disj : e.Disjoint) (safe : ProgressSafe s e) :
    (∃ tr, (q, tr) ∈ (tree e p).leaves ∧ tr.apply false .empty = gs) ↔
      (q, gs) ∈ t.extractCaptures p := by
  constructor
  · rintro ⟨tr, h, rfl⟩
    rw [apply_keep_eq_addCaptures]
    exact BacktrackingTree.mem_extractCaptures_of_captures valid disj (captures_of_leaf h)
  · intro h
    obtain ⟨g, c, rfl⟩ := BacktrackingTree.captures_of_mem_extractCaptures valid h disj
    obtain ⟨tr, ht, rfl⟩ := leaf_of_captures c safe
    exact ⟨tr, ht, apply_keep_eq_addCaptures _ _⟩

end Regex.Data.Expr.Linden

end
