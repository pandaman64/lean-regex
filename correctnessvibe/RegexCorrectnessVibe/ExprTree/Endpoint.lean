module

public import RegexCorrectnessVibe.ExprTree.Captures
import RegexCorrectnessVibe.ExprTree.Fusion
import Mathlib.Data.Nat.Find

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)
set_option autoImplicit false

namespace Regex.Data.Expr.Ordered

variable {s : String}

private theorem memChoiceOf {x : Hit s} {g a b}
    (h : x ∈ a.leaves ∨ x ∈ b.leaves) : x ∈ (choice g a b).leaves := by
  cases g <;> simpa [choice, Tree.leaves, or_comm] using h

private inductive Chain (e : Expr) : Nat → s.Pos → s.Pos → Prop where
  | nil (p : s.Pos) : Chain e 0 p p
  | cons {n : Nat} {p r q : s.Pos} {c : CaptureGroups s}
      (head : e.Captures p r c) (tail : Chain e n r q) : Chain e (n + 1) p q

private theorem chain_of_optional {e : Expr} {g : Bool} {p q : s.Pos} {c : CaptureGroups s}
    (h : (.loop false g e : Expr).Captures p q c) : ∃ n, Chain e n p q := by
  generalize he : Expr.loop false g e = a at h
  induction h <;> cases he
  case loopEpsilon => exact ⟨0, .nil _⟩
  case loopConcat cap _ _ ih =>
    obtain ⟨n, tail⟩ := ih rfl
    exact ⟨n + 1, .cons cap tail⟩

private def FreshComplete (s : String) (e : Expr) : Prop :=
  ∀ {p q : s.Pos} {c : CaptureGroups s}, e.Captures p q c →
    ∃ x ∈ (eval e p none).leaves, x.stop = q

/-- The incoming hit matches the first iteration of a shortest nonempty chain.
An empty iteration can be deleted if another one remains. A fused adjacent pair
would also shorten the chain, so the next hit must replay under the current mark. -/
private theorem shortestLoopTail {e : Expr} (ih : FreshComplete s e) (g : Bool)
    {n : Nat} {p q : s.Pos} {x : Hit s} {c : CaptureGroups s}
    (hx : x ∈ (eval e p none).leaves) (head : e.Captures p x.stop c)
    (tail : Chain e n x.stop q) (shortest : ∀ k, Chain e (k + 1) p q → n ≤ k)
    (acc : Writes s) : ∃ z ∈ (evalLoopTail g (eval e) { x with writes := acc }).leaves,
      z.stop = q := by
  induction n generalizing p x c acc with
  | zero =>
    cases tail
    refine ⟨{ x with writes := acc }, ?_, rfl⟩
    rw [evalLoopTail]
    exact memChoiceOf (Or.inr (by simp [Tree.leaves]))
  | succ n next =>
    cases tail with
    | @cons _ _ r _ _ cap rest =>
      obtain ⟨y, hy, rfl⟩ := ih cap
      have noFusion : ¬ ∃ c, e.Captures p y.stop c := by
        rintro ⟨_, fused⟩
        have := shortest n (.cons fused rest)
        omega
      have advance : x.stop < y.stop :=
        Std.lt_iff_le_and_ne.mpr ⟨cap.le, fun eq => noFusion ⟨_, eq ▸ head⟩⟩
      have replay := (fuse_or_replay hx hy).resolve_left noFusion
      have shorter (k : Nat) (h : Chain e (k + 1) x.stop q) : n ≤ k := by
        exact Nat.le_of_succ_le_succ (shortest (k + 1) (.cons head h))
      obtain ⟨z, hz, hstop⟩ := next hy cap rest shorter (acc ++ y.writes)
      refine ⟨z, ?_, hstop⟩
      rw [evalLoopTail]
      apply memChoiceOf (Or.inl ?_)
      cases hmark : x.last with
      | none => exact (noFusion ⟨_, (last_eq_none hx).mp hmark ▸ cap⟩).elim
      | some path =>
        apply mem_bind_intro (hmark ▸ replay)
        simpa [advance] using hz

public section

/-- A capture derivation's endpoint occurs in a fresh evaluation, possibly with
other capture writes. -/
theorem captures_eval_has_endpoint {e : Expr} {p q : s.Pos} {c : CaptureGroups s}
    (cap : e.Captures p q c) : ∃ x ∈ (eval e p none).leaves, x.stop = q := by
  induction e generalizing p q c with
  | empty => cases cap
  | epsilon =>
    cases cap
    exact ⟨⟨p, [], none⟩, by simp [eval, Tree.leaves], rfl⟩
  | anchor a =>
    cases cap with
    | anchor h =>
      exact ⟨⟨p, [], none⟩, by simp [eval, h, Tree.leaves], rfl⟩
  | char a =>
    cases cap with
    | char ne h =>
      exact ⟨⟨p.next ne, [], some .here⟩, by simp [eval, atom, ne, h, Tree.leaves], rfl⟩
  | classes cs =>
    cases cap with
    | sparse ne h =>
      exact ⟨⟨p.next ne, [], some .here⟩, by simp [eval, atom, ne, h, Tree.leaves], rfl⟩
  | group tag a ih =>
    cases cap with
    | group cap =>
      obtain ⟨x, hx, rfl⟩ := ih cap
      refine ⟨{ x with writes := (2 * tag, p) :: x.writes ++ [(2 * tag + 1, x.stop)] }, ?_, rfl⟩
      simp only [eval, Option.isSome_none, Bool.false_eq_true, and_false, ite_false]
      exact mem_bind_intro hx (by simp [Tree.leaves])
  | alternate a b ia ib =>
    cases cap with
    | alternateLeft cap =>
      obtain ⟨x, hx, rfl⟩ := ia cap
      refine ⟨{ x with last := x.last.map .left }, ?_, rfl⟩
      simp only [eval, lhs, rhs, Tree.leaves, List.mem_append]
      exact Or.inl (mem_bind_intro hx (by simp [Tree.leaves]))
    | alternateRight cap =>
      obtain ⟨x, hx, rfl⟩ := ib cap
      refine ⟨{ x with last := x.last.map .right }, ?_, rfl⟩
      simp only [eval, lhs, rhs, Tree.leaves, List.mem_append]
      exact Or.inr (mem_bind_intro hx (by simp [Tree.leaves]))
  | concat a b ia ib =>
    cases cap with
    | concat left right =>
      obtain ⟨x, hx, rfl⟩ := ia left
      obtain ⟨y, hy, rfl⟩ := ib right
      refine ⟨⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩, ?_, rfl⟩
      simp only [eval, lhs, rhs, Option.isSome_none, Bool.false_eq_true, and_false, ite_false, ite_self]
      exact mem_bind_intro hx (mem_bind_intro hy (by simp [Tree.leaves]))
  | loop req g a ih =>
    cases cap with
    | loopEpsilon =>
      refine ⟨⟨p, [], none⟩, ?_, rfl⟩
      simp only [eval, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false]
      exact memChoiceOf (Or.inr (by simp [Tree.leaves]))
    | loopConcat first rest =>
      classical
      obtain ⟨n, tail⟩ := chain_of_optional rest
      have existsChain : ∃ n, Chain a (n + 1) p q := ⟨n, .cons first tail⟩
      have shortest := Nat.find_spec existsChain
      cases shortest with
      | cons head tail =>
        obtain ⟨x, hx, hstop⟩ := ih head
        rw [← hstop] at head tail
        obtain ⟨z, hz, endEq⟩ := shortestLoopTail (fun cap => ih cap) g hx head tail
          (fun _ h => Nat.find_min' existsChain h) x.writes
        have take : z ∈ ((eval a p none).bind (evalLoopTail g (eval a))).leaves :=
          mem_bind_intro hx hz
        refine ⟨z, ?_, endEq⟩
        simp only [eval, Option.isSome_none, Bool.and_false, Bool.false_eq_true, and_false, ite_false]
        cases req
        · exact memChoiceOf (Or.inl take)
        · exact take

/-- A capture derivation's endpoint occurs in the raw ordered tree. -/
theorem captures_tree_has_endpoint {e : Expr} {p q : s.Pos} {c : CaptureGroups s}
    (h : e.Captures p q c) : ∃ writes, (q, writes) ∈ (tree e p).leaves := by
  obtain ⟨x, hx, rfl⟩ := captures_eval_has_endpoint h
  exact ⟨x.writes, mem_bind_intro hx (by simp [Tree.leaves])⟩

end
end Regex.Data.Expr.Ordered
