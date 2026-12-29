module

public import RegexCorrectnessVibe.ExprTree.Basic
public import RegexCorrectness.Data.Expr.Semantics.Captures

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)
set_option autoImplicit false

public section

namespace Regex.Data

/-- The writes of a capture derivation in execution order. -/
def CaptureGroups.writes {s : String} : CaptureGroups s → List (Nat × Pos s)
  | .empty => []
  | .group tag p q inner => (2 * tag, p) :: (inner.writes ++ [(2 * tag + 1, q)])
  | .concat l r => l.writes ++ r.writes

namespace Expr.Ordered

/-- Match one expression and then the remainder, preserving write order. -/
private def CaptureThen {s : String} (e : Expr) (rest : s.Pos → s.Pos → Writes s → Prop)
    (p q : s.Pos) (w : Writes s) : Prop :=
  ∃ m groups tail, e.Captures p m groups ∧ rest m q tail ∧ w = groups.writes ++ tail

private def CaptureEnd {s : String} (p q : s.Pos) (w : Writes s) : Prop :=
  q = p ∧ w = []

/-- What remains after the expression in the hole has finished. The expression
is rebuilt while unwinding so a loop frame recovers its entire body. -/
private def CaptureSuffix {s : String} (finished : Expr) (ctx : Context)
    (p q : s.Pos) (w : Writes s) : Prop :=
  match ctx with
  | [] => CaptureEnd p q w
  | .concatLeft r :: rest => CaptureThen r (CaptureSuffix (.concat finished r) rest) p q w
  | .concatRight l :: rest => CaptureSuffix (.concat l finished) rest p q w
  | .altLeft r :: rest => CaptureSuffix (.alternate finished r) rest p q w
  | .altRight l :: rest => CaptureSuffix (.alternate l finished) rest p q w
  | .groupBody tag :: rest =>
    ∃ tail, w = (2 * tag + 1, p) :: tail ∧ CaptureSuffix (.group tag finished) rest p q tail
  | .loopBody req g :: rest =>
    CaptureThen (.loop false g finished) (CaptureSuffix (.loop req g finished) rest) p q w

private def CursorCaptures {s : String} (cur : Cursor) (p q : s.Pos) (w : Writes s) : Prop :=
  match cur with
  | .accept => CaptureEnd p q w
  | .enter e ctx => CaptureThen e (CaptureSuffix e ctx) p q w
  | .close tag body ctx => CaptureSuffix body (.groupBody tag :: ctx) p q w
  | .back req g body ctx => CaptureSuffix body (.loopBody req g :: ctx) p q w

private theorem capture_enter {s : String} (e : Expr) (ctx : Context) (p q : s.Pos) (w : Writes s) :
    CursorCaptures (enter e ctx) p q w ↔ CaptureThen e (CaptureSuffix e ctx) p q w := by
  induction e generalizing ctx p w with
  | concat l r il _ =>
    rw [enter, il]
    change CaptureThen l (CaptureThen r (CaptureSuffix (.concat l r) ctx)) p q w ↔ _
    constructor
    · rintro ⟨m, gl, v, hl, ⟨n, gr, tail, hr, hs, rfl⟩, rfl⟩
      exact ⟨n, .concat gl gr, tail, .concat hl hr, hs,
        by simp [CaptureGroups.writes, List.append_assoc]⟩
    · rintro ⟨n, groups, tail, hc, hs, rfl⟩
      cases hc with
      | concat hl hr =>
        exact ⟨_, _, _, hl, ⟨n, _, tail, hr, hs, rfl⟩,
          by simp [CaptureGroups.writes, List.append_assoc]⟩
  | empty | epsilon | anchor | char | classes | group | alternate | loop => rfl

private theorem capture_resume {s : String} (e : Expr) (ctx : Context) (p q : s.Pos) (w : Writes s) :
    CursorCaptures (resume e ctx) p q w ↔ CaptureSuffix e ctx p q w := by
  induction ctx generalizing e with
  | nil => rfl
  | cons f rest ih =>
    cases f with
    | concatLeft r => exact capture_enter r (.concatRight e :: rest) p q w
    | concatRight | altLeft | altRight => exact ih _
    | groupBody | loopBody => rfl

private def StepCaptures {s : String} (st : Step) (p q : s.Pos) (w : Writes s) : Prop :=
  match st with
  | .reject => False
  | .accept => CaptureEnd p q w
  | .epsilon k => CursorCaptures k p q w
  | .anchor a k => a.test p ∧ CursorCaptures k p q w
  | .char c k => ∃ h : p ≠ s.endPos, p.get h = c ∧ CursorCaptures k (p.next h) q w
  | .classes cs k => ∃ h : p ≠ s.endPos, p.get h ∈ cs ∧ CursorCaptures k (p.next h) q w
  | .save slot k => ∃ tail, w = (slot, p) :: tail ∧ CursorCaptures k p q tail
  | .fork l r => CursorCaptures l p q w ∨ CursorCaptures r p q w

private theorem capture_ordered {s : String} {g : Bool} {again exit : Cursor}
    {p q : s.Pos} {w : Writes s} (h : StepCaptures (ordered g again exit) p q w) :
    CursorCaptures again p q w ∨ CursorCaptures exit p q w := by
  cases g
  · exact h.symm
  · exact h

private theorem capture_atom {s : String} {e : Expr} {ctx : Context} {p m q : s.Pos}
    {w : Writes s} (hc : e.Captures p m .empty) (h : CursorCaptures (resume e ctx) m q w) :
    CursorCaptures (.enter e ctx) p q w :=
  ⟨m, .empty, w, hc, (capture_resume ..).mp h, rfl⟩

private theorem capture_loop_again {s : String} {req g : Bool} {body : Expr} {ctx : Context}
    {p q : s.Pos} {w : Writes s}
    (required : Bool)
    (h : CursorCaptures (enter body (.loopBody req g :: ctx)) p q w) :
    CaptureThen (.loop required g body) (CaptureSuffix (.loop req g body) ctx) p q w := by
  obtain ⟨m, gl, tail, hl, hs, rfl⟩ := (capture_enter ..).mp h
  obtain ⟨n, gr, tail', hr, hs', rfl⟩ := hs
  exact ⟨n, .concat gl gr, tail', .loopConcat hl hr, hs',
    by simp [CaptureGroups.writes, List.append_assoc]⟩

private theorem capture_back_exit {s : String} {req g : Bool} {body : Expr} {ctx : Context}
    {p q : s.Pos} {w : Writes s}
    (h : CursorCaptures (resume (.loop req g body) ctx) p q w) :
    CursorCaptures (.back req g body ctx) p q w :=
  ⟨p, .empty, w, .loopEpsilon, (capture_resume ..).mp h, rfl⟩

private theorem capture_step {s : String} {cur : Cursor} {p q : s.Pos} {w : Writes s}
    (h : StepCaptures (step cur) p q w) : CursorCaptures cur p q w := by
  cases cur with
  | accept => exact h
  | close tag body ctx =>
    obtain ⟨tail, rfl, hs⟩ := h
    exact ⟨tail, rfl, (capture_resume ..).mp hs⟩
  | back req g body ctx =>
    exact (capture_ordered h).elim (capture_loop_again false) capture_back_exit
  | enter e ctx =>
    cases e with
    | empty => exact False.elim h
    | epsilon => exact capture_atom .epsilon h
    | anchor a => exact capture_atom (.anchor h.1) h.2
    | char c =>
      obtain ⟨hp, hc, hs⟩ := h
      exact capture_atom (.char hp hc) hs
    | classes cs =>
      obtain ⟨hp, hc, hs⟩ := h
      exact capture_atom (.sparse hp hc) hs
    | concat l r => exact (capture_enter ..).mp h
    | alternate l r =>
      rcases h with hl | hr
      · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := (capture_enter ..).mp hl
        exact ⟨m, groups, tail, .alternateLeft cap, rest, rfl⟩
      · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := (capture_enter ..).mp hr
        exact ⟨m, groups, tail, .alternateRight cap, rest, rfl⟩
    | group tag body =>
      obtain ⟨tail, rfl, hs⟩ := h
      obtain ⟨m, groups, rest, cap, close, rfl⟩ := (capture_enter ..).mp hs
      obtain ⟨rest', rfl, outer⟩ := close
      exact ⟨m, .group tag p m groups, rest', .group cap, outer,
        by simp [CaptureGroups.writes, List.append_assoc]⟩
    | loop req g body =>
      cases req with
      | true => exact capture_loop_again true h
      | false =>
        by_cases hc : body.mustConsume = true
        · simpa only [step, Bool.false_eq_true, ite_false, hc, ite_true, StepCaptures,
            CursorCaptures, CaptureSuffix] using h
        · simp only [step, Bool.false_eq_true, ite_false, hc] at h
          exact (capture_ordered h).elim (capture_loop_again false) (capture_atom .loopEpsilon)

/-- The accumulator is newest first; the cursor meaning emits writes oldest first. -/
private theorem capture_run {s : String} (fuel : Nat) {cur : Cursor} {p q : s.Pos}
    {seen : List Cursor} {acc writes : Writes s}
    (hit : (q, writes) ∈ (run fuel cur p seen acc).leaves) :
    ∃ w, CursorCaptures cur p q w ∧ writes = acc.reverse ++ w := by
  induction fuel generalizing cur p seen acc with
  | zero => simp [run, Tree.leaves] at hit
  | succ fuel ih =>
    rw [run] at hit
    by_cases visited : cur ∈ seen
    · simp [visited, Tree.leaves] at hit
    simp only [visited, ite_false] at hit
    have lift {w} (hs : StepCaptures (step cur) p q w) (eq : writes = acc.reverse ++ w) :
        ∃ v, CursorCaptures cur p q v ∧ writes = acc.reverse ++ v :=
      ⟨w, capture_step hs, eq⟩
    cases he : step cur with
    | reject => simp [he, Tree.leaves] at hit
    | accept =>
      simp [he, Tree.leaves] at hit
      obtain ⟨rfl, rfl⟩ := hit
      exact lift (w := []) (by rw [he]; exact ⟨rfl, rfl⟩) (by simp)
    | epsilon next =>
      rw [he] at hit
      obtain ⟨w, rest, eq⟩ := ih hit
      exact lift (by rw [he]; exact rest) eq
    | anchor a next =>
      rw [he] at hit
      dsimp only at hit
      split at hit
      next ht =>
        obtain ⟨w, rest, eq⟩ := ih hit
        exact lift (by rw [he]; exact ⟨ht, rest⟩) eq
      next => simp [Tree.leaves] at hit
    | char c next | classes c next =>
      rw [he] at hit
      dsimp only at hit
      split at hit
      next hp =>
        split at hit
        next ht =>
          obtain ⟨w, rest, eq⟩ := ih hit
          exact lift (by rw [he]; exact ⟨hp, ht, rest⟩) eq
        next => simp [Tree.leaves] at hit
      next => simp [Tree.leaves] at hit
    | save slot next =>
      rw [he] at hit
      obtain ⟨w, rest, eq⟩ := ih hit
      exact lift (w := (slot, p) :: w) (by rw [he]; exact ⟨w, rfl, rest⟩)
        (by simpa [List.reverse_cons, List.append_assoc] using eq)
    | fork l r =>
      simp only [he, Tree.leaves, List.mem_append] at hit
      rcases hit with hit | hit
      · obtain ⟨w, rest, eq⟩ := ih hit
        exact lift (by rw [he]; exact Or.inl rest) eq
      · obtain ⟨w, rest, eq⟩ := ih hit
        exact lift (by rw [he]; exact Or.inr rest) eq

/-- Each raw leaf has a capture derivation with the same endpoint and exact ordered writes. -/
theorem captures_of_mem_leaves {s : String} {e : Expr} {p q : s.Pos} {writes : Writes s}
    (hit : (q, writes) ∈ (tree e p).leaves) :
    ∃ groups, e.Captures p q groups ∧ writes = groups.writes := by
  unfold tree at hit
  obtain ⟨w, h, eq⟩ := capture_run _ hit
  obtain ⟨m, groups, tail, cap, final, trace⟩ := (capture_enter ..).mp h
  obtain ⟨rfl, rfl⟩ := final
  exact ⟨groups, cap, by simpa [trace] using eq⟩

end Expr.Ordered

end Regex.Data

end
