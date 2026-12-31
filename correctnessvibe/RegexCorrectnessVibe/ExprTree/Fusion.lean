module

public import RegexCorrectnessVibe.ExprTree.Captures

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)

set_option autoImplicit false

public section

namespace Regex.Data.Expr.Ordered

variable {s : String}

theorem mem_bind_intro {α β : Type} {t : Tree α} {k : α → Tree β}
    {x : α} {y : β} (hx : x ∈ t.leaves) (hy : y ∈ (k x).leaves) :
    y ∈ (t.bind k).leaves := by
  exact mem_bind_iff.mpr ⟨x, hx, hy⟩

private theorem append_optional {a : Expr} {g req : Bool} {p q r : s.Pos}
    {c d : CaptureGroups s} (h : (Expr.loop req g a).Captures p q c)
    (k : (Expr.loop false g a).Captures q r d) :
    ∃ f, (Expr.loop req g a).Captures p r f := by
  generalize he : Expr.loop req g a = e at h
  induction h generalizing req with
  | loopEpsilon => cases he; exact ⟨_, k⟩
  | loopConcat h _ _ ih =>
    cases he
    obtain ⟨_, ht⟩ := ih k rfl
    exact ⟨_, .loopConcat h ht⟩
  | _ => contradiction

private theorem to_optional {a : Expr} {g req : Bool} {p q : s.Pos}
    {c : CaptureGroups s} (h : (Expr.loop req g a).Captures p q c) :
    (Expr.loop false g a).Captures p q c := by
  cases h with
  | loopEpsilon => exact .loopEpsilon
  | loopConcat h t => exact .loopConcat h t

private theorem capture_exists {e : Expr} {p : s.Pos} {m : Mark} {x : Hit s}
    (h : x ∈ (eval e p m).leaves) : ∃ c, e.Captures p x.stop c := by
  obtain ⟨c, hc, _⟩ := sound e p m x h
  exact ⟨c, hc⟩

private theorem lhs_map_left (m : Mark) : lhs (m.map .left) = m := by cases m <;> rfl

private theorem rhs_map_right (m : Mark) : rhs (m.map .right) = m := by cases m <;> rfl

private theorem lhs_map_right (m : Mark) : lhs (m.map .right) = none := by cases m <;> rfl

private theorem rhs_map_left (m : Mark) : rhs (m.map .left) = none := by cases m <;> rfl

private theorem replay_of_no_fusion {e : Expr} {p : s.Pos} {x y : Hit s}
    (hx : x ∈ (eval e p none).leaves) (hy : y ∈ (eval e x.stop none).leaves) :
    (¬ ∃ c, e.Captures p y.stop c) → y ∈ (eval e x.stop x.last).leaves := by
  intro noFusion
  induction e generalizing p x y with
  | empty => simp [eval, Tree.leaves] at hx
  | epsilon | anchor | char | classes => exact hy
  | alternate a b ia ib =>
    simp only [eval, lhs, rhs, Tree.leaves, List.mem_append] at hx hy
    rcases hx with hx | hx
    · obtain ⟨u, hu, he⟩ := memBind hx
      simp [Tree.leaves] at he; subst x
      rcases hy with hy | hy
      · obtain ⟨v, hv, he⟩ := memBind hy
        simp [Tree.leaves] at he; subst y
        have hr := ia hu hv (fun ⟨_, hc⟩ => noFusion ⟨_, .alternateLeft hc⟩)
        simp only [eval, Tree.leaves, List.mem_append]
        exact .inl (mem_bind_intro (by simpa only [lhs_map_left] using hr) (by simp [Tree.leaves]))
      · simp only [eval, Tree.leaves, List.mem_append]
        exact .inr (by simpa only [rhs_map_left] using hy)
    · obtain ⟨u, hu, he⟩ := memBind hx
      simp [Tree.leaves] at he; subst x
      rcases hy with hy | hy
      · simp only [eval, Tree.leaves, List.mem_append]
        exact .inl (by simpa only [lhs_map_right] using hy)
      · obtain ⟨v, hv, he⟩ := memBind hy
        simp [Tree.leaves] at he; subst y
        have hr := ib hu hv (fun ⟨_, hc⟩ => noFusion ⟨_, .alternateRight hc⟩)
        simp only [eval, Tree.leaves, List.mem_append]
        exact .inr (mem_bind_intro (by simpa only [rhs_map_right] using hr) (by simp [Tree.leaves]))
  | group tag a ih =>
    simp only [eval, Option.isSome_none, Bool.false_eq_true, and_false, ite_false] at hx hy
    obtain ⟨u, hu, he⟩ := memBind hx
    simp [Tree.leaves] at he; subst x
    obtain ⟨v, hv, he⟩ := memBind hy
    simp [Tree.leaves] at he; subst y
    have hs : v.stop ≠ u.stop := by
      intro eq
      obtain ⟨_, hc⟩ := capture_exists hu
      exact noFusion ⟨_, eq ▸ Expr.Captures.group (tag := tag) hc⟩
    simp only [eval]
    exact mem_bind_intro (ih hu hv (fun ⟨_, hc⟩ => noFusion ⟨_, .group hc⟩))
      (by simp [hs, Tree.leaves])
  | concat a b ia ib =>
    simp only [eval, lhs, rhs, Option.isSome_none, Bool.false_eq_true, and_false, ite_false,
      ite_self] at hx hy
    obtain ⟨a₁, ha₁, hx⟩ := memBind hx
    obtain ⟨b₁, hb₁, he⟩ := memBind hx
    simp [Tree.leaves] at he; subst x
    obtain ⟨a₂, ha₂, hy⟩ := memBind hy
    obtain ⟨b₂, hb₂, he⟩ := memBind hy
    simp [Tree.leaves] at he; subst y
    -- If the first right match is empty, the two left matches meet at the boundary.
    -- They cannot fuse, since we could then append the second right match.
    by_cases hb : b₁.stop = a₁.stop
    · have hb₀ := (last_eq_none hb₁).mpr hb
      obtain ⟨_, hcb⟩ := capture_exists hb₂
      have noLeft : ¬ ∃ c, a.Captures p a₂.stop c :=
        fun ⟨_, hc⟩ => noFusion ⟨_, .concat hc hcb⟩
      have ha : a₂.stop ≠ b₁.stop := by
        intro eq
        obtain ⟨_, hca⟩ := capture_exists ha₁
        exact noLeft ⟨_, (eq.trans hb) ▸ hca⟩
      have hr := ia ha₁ (hb ▸ ha₂) noLeft
      have hm : (b₁.last.map ConsumePath.right).or (a₁.last.map ConsumePath.left) =
          a₁.last.map ConsumePath.left := by
        rw [hb₀]; rfl
      simp only [eval, hm, lhs_map_left]
      apply mem_bind_intro (hb.symm ▸ hr)
      simp only [ha, false_and, ite_false]
      exact mem_bind_intro hb₂ (by simp [Tree.leaves])
    · have hbₙ : b₁.last ≠ none := fun h => hb ((last_eq_none hb₁).mp h)
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hbₙ
      have hm : (b₁.last.map ConsumePath.right).or (a₁.last.map ConsumePath.left) =
          some (.right r) := by
        simp [hr, Option.or]
      simp only [eval, hm, lhs, rhs, Option.isSome_none, Bool.false_eq_true, and_false, ite_false]
      apply mem_bind_intro ha₂
      refine mem_bind_intro (x := b₂) ?_ (by simp [Tree.leaves])
      by_cases ha : a₂.stop = b₁.stop
      · obtain ⟨_, hca⟩ := capture_exists ha₁
        have hrep := ib (y := b₂) hb₁ (ha ▸ hb₂) (fun ⟨_, hc⟩ => noFusion ⟨_, .concat hca hc⟩)
        simpa only [ha, hr, ite_true] using hrep
      · simpa only [ha, ite_false] using hb₂
  | loop req g a _ =>
    obtain ⟨_, hcx⟩ := capture_exists hx
    obtain ⟨_, hcy⟩ := capture_exists hy
    exact (noFusion (append_optional hcx (to_optional hcy))).elim

/-- Two fresh matches in succession either have an ordinary capture derivation
to the second endpoint or preserve the second hit when replayed with the first mark. -/
theorem fuse_or_replay {e : Expr} {p : s.Pos} {x y : Hit s}
    (hx : x ∈ (eval e p none).leaves) (hy : y ∈ (eval e x.stop none).leaves) :
    (∃ c, e.Captures p y.stop c) ∨ y ∈ (eval e x.stop x.last).leaves := by
  classical
  by_cases h : ∃ c, e.Captures p y.stop c
  · exact .inl h
  · exact .inr (replay_of_no_fusion hx hy h)

end Regex.Data.Expr.Ordered
