module

public import RegexCorrectnessVibe.ExprTree.Basic
public import RegexCorrectness.Data.Expr.Semantics.Captures
import all RegexCorrectnessVibe.ExprTree.Basic

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree)

public section

namespace Regex.Data

/-- The writes represented by a capture derivation, before any overwritten
slots are discarded. In a group the open and close surround the inner writes. -/
def CaptureGroups.writes {s : String} : CaptureGroups s → List (Nat × Pos s)
  | .empty => []
  | .group tag p q inner => (2 * tag, p) :: (inner.writes ++ [(2 * tag + 1, q)])
  | .concat l r => l.writes ++ r.writes

namespace Expr.Ordered

private def CapturesWrites {s : String} (e : Expr) (p q : Pos s) (w : List (Nat × Pos s)) : Prop :=
  ∃ groups, e.Captures p q groups ∧ w = groups.writes

/-- Forget priority and revisit checks, retaining the exact ordered effects
of each action. No NFA-side relation participates in this proof. -/
private def Meaning {s : String} (a : Action) (p q : Pos s) (w : List (Nat × Pos s)) : Prop :=
  match a with
  | .reject | .accept => False
  | .epsilon => CapturesWrites .epsilon p q w
  | .anchor a => CapturesWrites (.anchor a) p q w
  | .char c => CapturesWrites (.char c) p q w
  | .classes cs => CapturesWrites (.classes cs) p q w
  | .openGroup tag body => CapturesWrites (.group tag body) p q w
  | .closeGroup tag => q = p ∧ w = [(2 * tag + 1, p)]
  | .alternate l r => CapturesWrites (.alternate l r) p q w
  | .loopEntry required greedy body => CapturesWrites (.loop required greedy body) p q w
  | .loopBackedge greedy body => CapturesWrites (.loop false greedy body) p q w

private inductive Runs {s : String} : Continuation → Pos s → Pos s → List (Nat × Pos s) → Prop where
  | accept {key rest p} : Runs ((key, .accept) :: rest) p p []
  | step {key a rest p m q w v} : Meaning a p m w → Runs rest m q v →
    Runs ((key, a) :: rest) p q (w ++ v)

private theorem Runs.head {s : String} {key : Key} {a : Action} {k : Continuation}
    {p q : Pos s} {w : List (Nat × Pos s)} (h : Runs ((key, a) :: k) p q w)
    (nonaccept : a ≠ .accept) :
    ∃ m u v, Meaning a p m u ∧ Runs k m q v ∧ w = u ++ v := by
  cases h with
  | accept => exact (nonaccept rfl).elim
  | step eff rest => exact ⟨_, _, _, eff, rest, rfl⟩

private theorem Runs.enter_split {s : String} {addr : Address} {e : Expr} {k : Continuation}
    {p q : Pos s} {w : List (Nat × Pos s)} (run : Runs (enter addr e k) p q w) :
    ∃ m groups tail, e.Captures p m groups ∧ Runs k m q tail ∧ w = groups.writes ++ tail := by
  induction e generalizing addr k p q w with
  | empty => cases run with | step h _ => exact h.elim
  | concat l r ihl ihr =>
    obtain ⟨m, gl, tail, capl, rest, rfl⟩ := ihl run
    obtain ⟨m', gr, tail', capr, rest', rfl⟩ := ihr rest
    exact ⟨m', .concat gl gr, tail', .concat capl capr, rest', by simp [CaptureGroups.writes, List.append_assoc]⟩
  | epsilon | anchor | char | classes | group | alternate | loop =>
    cases run with
    | step eff rest =>
      obtain ⟨groups, cap, rfl⟩ := eff
      exact ⟨_, groups, _, cap, rest, rfl⟩

private def StepRuns {s : String} (step : Step) (p q : Pos s) (w : List (Nat × Pos s)) : Prop :=
  match step with
  | .reject => False
  | .accept => q = p ∧ w = []
  | .epsilon k => Runs k p q w
  | .anchor a k => a.test p ∧ Runs k p q w
  | .char c k => ∃ h : p ≠ s.endPos, p.get h = c ∧ Runs k (p.next h) q w
  | .classes cs k => ∃ h : p ≠ s.endPos, p.get h ∈ cs ∧ Runs k (p.next h) q w
  | .save slot k => ∃ v, w = (slot, p) :: v ∧ Runs k p q v
  | .choice l r => Runs l p q w ∨ Runs r p q w

private theorem StepRuns.choice' {s : String} {greedy : Bool} {again exit : Continuation}
    {p q : Pos s} {w : List (Nat × Pos s)} (h : StepRuns (orderedChoice greedy again exit) p q w) :
    Runs again p q w ∨ Runs exit p q w := by
  cases greedy
  · exact h.symm
  · exact h

private theorem Runs.loop_split {s : String} {required greedy : Bool} {addr : Address} {body : Expr}
    {back : Key} {k : Continuation} {p q : Pos s} {w : List (Nat × Pos s)}
    (h : Runs (enter addr body ((back, .loopBackedge greedy body) :: k)) p q w) :
    ∃ m groups tail, (Expr.loop required greedy body).Captures p m groups ∧
      Runs k m q tail ∧ w = groups.writes ++ tail := by
  obtain ⟨m, l, remaining, hl, back, rfl⟩ := h.enter_split
  obtain ⟨n, u, tail, hm, rest, rfl⟩ := back.head (by intro h; cases h)
  obtain ⟨r, hr, rfl⟩ := hm
  exact ⟨n, .concat l r, tail, .loopConcat hl hr, rest, by simp [CaptureGroups.writes, List.append_assoc]⟩

private theorem expand_sound {s : String} {key : Key} {action : Action} {k : Continuation}
    {p q : Pos s} {w : List (Nat × Pos s)} (h : StepRuns (expand key action k) p q w) :
    Runs ((key, action) :: k) p q w := by
  cases action with
  | reject => exact h.elim
  | accept =>
    obtain ⟨rfl, rfl⟩ := h
    exact .accept
  | epsilon => exact Runs.step (a := .epsilon) ⟨.empty, .epsilon, rfl⟩ h
  | anchor a => exact Runs.step (a := .anchor a) ⟨.empty, .anchor h.1, rfl⟩ h.2
  | char c =>
    obtain ⟨hp, hc, rest⟩ := h
    exact Runs.step (a := .char c) ⟨.empty, .char hp hc, rfl⟩ rest
  | classes cs =>
    obtain ⟨hp, hc, rest⟩ := h
    exact Runs.step (a := .classes cs) ⟨.empty, .sparse hp hc, rfl⟩ rest
  | openGroup tag body =>
    obtain ⟨v, rfl, h⟩ := h
    obtain ⟨m, groups, tail, cap, close, rfl⟩ := h.enter_split
    obtain ⟨q', u, restWrites, hc, rest, rfl⟩ := close.head (by intro h; cases h)
    obtain ⟨atClose, rfl⟩ := hc
    subst q'
    have eff : Meaning (.openGroup tag body) p m (CaptureGroups.group tag p m groups).writes :=
      ⟨.group tag p m groups, .group cap, rfl⟩
    simpa only [CaptureGroups.writes, List.cons_append, List.append_assoc] using Runs.step (key := key) eff rest
  | closeGroup tag =>
    obtain ⟨v, rfl, rest⟩ := h
    exact Runs.step (a := .closeGroup tag) ⟨rfl, rfl⟩ rest
  | alternate l r =>
    change Runs (enter _ l k) p q w ∨ Runs (enter _ r k) p q w at h
    rcases h with h | h
    · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := h.enter_split
      exact .step ⟨groups, .alternateLeft cap, rfl⟩ rest
    · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := h.enter_split
      exact .step ⟨groups, .alternateRight cap, rfl⟩ rest
  | loopEntry required greedy body =>
    cases required
    · by_cases consumes : body.mustConsume = true
      · simp only [expand, Bool.false_eq_true, ite_false, consumes, ite_true, StepRuns] at h
        obtain ⟨m, u, v, eff, rest, rfl⟩ := h.head (by intro h; cases h)
        exact .step eff rest
      · simp only [expand, Bool.false_eq_true, ite_false, consumes] at h
        rcases h.choice' with again | exit
        · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := again.loop_split (required := false)
          exact .step ⟨groups, cap, rfl⟩ rest
        · exact Runs.step (a := .loopEntry false greedy body) ⟨.empty, .loopEpsilon, rfl⟩ exit
    · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := Runs.loop_split (required := true) h
      exact .step ⟨groups, cap, rfl⟩ rest
  | loopBackedge greedy body =>
    rcases StepRuns.choice' h with again | exit
    · obtain ⟨m, groups, tail, cap, rest, rfl⟩ := again.loop_split (required := false)
      exact .step ⟨groups, cap, rfl⟩ rest
    · exact Runs.step (a := .loopBackedge greedy body) ⟨.empty, .loopEpsilon, rfl⟩ exit

private theorem run_sound {s : String} (all : List Key) (k : Continuation) (p : Pos s)
    (fresh : List Key) (acc : List (Nat × Pos s)) {q : Pos s} {writes : List (Nat × Pos s)}
    (hit : (q, writes) ∈ (run all k p fresh acc).leaves) :
    ∃ w, Runs k p q w ∧ writes = acc.reverse ++ w := by
  cases k with
  | nil => simp [run, Tree.leaves] at hit
  | cons item k =>
    obtain ⟨key, action⟩ := item
    rw [run] at hit
    by_cases hv : key ∈ fresh
    · simp only [hv, dite_true] at hit
      have lift {w} (step : StepRuns (expand key action k) p q w) (eq : writes = acc.reverse ++ w) :
          ∃ v, Runs ((key, action) :: k) p q v ∧ writes = acc.reverse ++ v :=
        ⟨w, expand_sound step, eq⟩
      cases he : expand key action k with
      | reject => simp [he, Tree.leaves] at hit
      | accept =>
        simp [he, Tree.leaves] at hit
        obtain ⟨rfl, rfl⟩ := hit
        exact lift (w := []) (by rw [he]; exact ⟨rfl, rfl⟩) (by simp)
      | epsilon next =>
        rw [he] at hit
        obtain ⟨w, rest, eq⟩ := run_sound all next p (fresh.erase key) acc hit
        exact lift (by rw [he]; exact rest) eq
      | anchor a next =>
        rw [he] at hit
        dsimp only at hit
        split at hit
        next ht =>
          obtain ⟨w, rest, eq⟩ := run_sound all next p (fresh.erase key) acc hit
          exact lift (by rw [he]; exact ⟨ht, rest⟩) eq
        next => simp [Tree.leaves] at hit
      | char c next | classes c next =>
        rw [he] at hit
        dsimp only at hit
        split at hit
        next hp =>
          split at hit
          next ht =>
            obtain ⟨w, rest, eq⟩ := run_sound all next (p.next hp) all acc hit
            exact lift (by rw [he]; exact ⟨hp, ht, rest⟩) eq
          next => simp [Tree.leaves] at hit
        next => simp [Tree.leaves] at hit
      | save slot next =>
        rw [he] at hit
        obtain ⟨w, rest, eq⟩ := run_sound all next p (fresh.erase key) ((slot, p) :: acc) hit
        exact lift (w := (slot, p) :: w) (by rw [he]; exact ⟨w, rfl, rest⟩)
          (by simpa [List.reverse_cons, List.append_assoc] using eq)
      | choice l r =>
        simp only [he, Tree.leaves, List.mem_append] at hit
        rcases hit with hit | hit
        · obtain ⟨w, rest, eq⟩ := run_sound all l p (fresh.erase key) acc hit
          exact lift (by rw [he]; exact Or.inl rest) eq
        · obtain ⟨w, rest, eq⟩ := run_sound all r p (fresh.erase key) acc hit
          exact lift (by rw [he]; exact Or.inr rest) eq
    · simp [hv, Tree.leaves] at hit
termination_by (remaining p, fresh.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (length_erase_lt hv)
    | exact Prod.Lex.left _ _ (remaining_next_lt (by assumption))

/-- Every successful Expr leaf has a derivation in the older relation, with
the same endpoint and exact ordered capture writes. -/
theorem captures_of_mem_leaves {s : String} {e : Expr} {p q : Pos s}
    {writes : List (Nat × Pos s)} (hit : (q, writes) ∈ (tree e p).leaves) :
    ∃ groups, e.Captures p q groups ∧ writes = groups.writes := by
  unfold tree at hit
  obtain ⟨w, run, eq⟩ := run_sound _ _ _ _ _ hit
  obtain ⟨m, groups, tail, cap, finalRun, trace⟩ := run.enter_split
  cases finalRun with
  | accept => exact ⟨groups, cap, by simpa [trace] using eq⟩
  | step h _ => exact h.elim

end Expr.Ordered

end Regex.Data

end
