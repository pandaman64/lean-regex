module

public import RegexCorrectnessVibe.ExprTree.Basic
public import RegexCorrectnessVibe.Backtracking.Fuel

open Regex.NFA.Semantics.Backtracking
open Regex.Data

@[expose] public section

namespace Regex.Data.Expr.Ordered.Direct
open Regex (NFA)
variable {s : String}



def run (code : Array NFA.Node) (pc : Nat) (p : s.Pos) (seen : List Nat) (slots : Slots s) :=
  explore code (budget code.size p seen) pc p seen slots

def Valid (code : Array NFA.Node) (seen : List Nat) :=
  seen.Nodup ∧ ∀ j ∈ seen, j < code.size

abbrev Region := Nat → Prop

def Fresh (I : Region) (seen : List Nat) := ∀ j ∈ seen, ¬ I j

def Outside (I : Region) (before after : List Nat) :=
  ∀ j, ¬ I j → (j ∈ after ↔ j ∈ before)

def replay (slots : Slots s) (w : Writes s) : Slots s :=
  w.foldl (fun a (i,p) j => if j = i then some p else a j) slots

@[simp] theorem replay_append (slots : Slots s) (w v : Writes s) :
    replay slots (w ++ v) = replay (replay slots w) v := by simp [replay,List.foldl_append]

theorem valid_cons {code : Array NFA.Node} {seen pc} (v : Valid code seen)
    (fresh : pc ∉ seen) (bounded : pc < code.size) : Valid code (pc :: seen) :=
  ⟨List.nodup_cons.mpr ⟨fresh,v.1⟩, fun j h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact bounded
    · exact v.2 j h⟩

theorem run_seen (code : Array NFA.Node) (pc : Nat) (p : s.Pos) (seen : List Nat)
    (slots : Slots s) (h : pc ∈ seen) : run code pc p seen slots = .fail := by
  unfold run
  cases hb : budget code.size p seen with
  | zero => rfl
  | succ n => simp [explore,h]

def fork (g : Bool) {α : Type} (l r : Tree α) := if g then Tree.fork l r else Tree.fork r l

theorem run_split {code : Array NFA.Node} {pc l r : Nat} {p : s.Pos} {seen} {slots : Slots s} {g : Bool}
    (nd : code[pc]? = some (if g then .split l r else .split r l)) (v : Valid code seen)
    (fresh : pc ∉ seen) (bounded : pc < code.size) :
    run code pc p seen slots = fork g (run code l p (pc :: seen) slots) (run code r p (pc :: seen) slots) := by
  obtain ⟨nodup,bounds,lt⟩ := budget_cons (s := s) p fresh bounded v.1 v.2
  unfold run
  cases hb : budget code.size p seen with
  | zero => omega
  | succ n =>
    have h := Nat.le_of_lt_succ (hb ▸ lt)
    have stable (j) := explore_stable (pc := j) (slots := slots) h (Nat.le_refl _) nodup bounds
    cases g <;> simp [explore, fresh, nd, fork,stable]

-- This interface describes the *result* of a body invocation, not its execution.
structure Body (code : Array NFA.Node) (back : Nat) (meaning : Meaning s) where
  entry : Nat
  region : Region
  backOutside : ¬ region back
  marked : ConsumePath → List Nat → Prop
  correct : ∀ (p : s.Pos) (seen : List Nat) (slots : Slots s) (m : Mark)
    (_v : Valid code seen),
    (match m with | none => Fresh region seen | some r => marked r seen) →
    ∀ (K : Hit s → Tree (s.Pos × Slots s)),
    (∀ x ∈ (meaning p m).leaves, ∀ after, Valid code after →
      ((x.stop = p ∧ x.last = none ∧ entry ∈ after ∧ Outside region seen after) ∨
        (p < x.stop ∧ ∃ r, x.last = some r ∧ marked r after ∧ Fresh (fun j => ¬ region j) after)) →
      run code back x.stop after (replay slots x.writes) = K x) →
    run code entry p seen slots = (meaning p m).bind K
  markedOutside : ∀ {r u v}, (∀ j, region j → (j ∈ u ↔ j ∈ v)) → marked r u → marked r v

theorem bind_fork {α β} (g : Bool) (a b : Tree α) (k : α → Tree β) :
    (fork g a b).bind k = fork g (a.bind k) (b.bind k) := by cases g <;> rfl

theorem bind_assoc {α β γ} (t : Tree α) (k : α → Tree β) (l : β → Tree γ) :
    (t.bind k).bind l = t.bind (fun x => (k x).bind l) := by
  induction t <;> simp [Tree.bind, *]

theorem mem_bind_of {α β : Type} {t : Tree α} {k : α → Tree β} {x : α} {y : β}
    (hx : x ∈ t.leaves) (hy : y ∈ (k x).leaves) : y ∈ (t.bind k).leaves := by
  induction t with
  | fail => simp [Tree.leaves] at hx
  | done a => simp [Tree.leaves] at hx; subst a; exact hy
  | fork l r il ir =>
    simp only [Tree.bind, Tree.leaves, List.mem_append] at hx ⊢
    exact hx.elim (fun h => Or.inl (il h)) (fun h => Or.inr (ir h))

theorem mem_fork_left {α : Type} {a b : Tree α} {x : α} (g : Bool) (h : x ∈ a.leaves) :
    x ∈ (fork g a b).leaves := by
  cases g <;> simp [fork,Tree.leaves,h]

theorem mem_fork_right {α : Type} {a b : Tree α} {x : α} (g : Bool) (h : x ∈ b.leaves) :
    x ∈ (fork g a b).leaves := by
  cases g <;> simp [fork,Tree.leaves,h]

def BodyReady {code back f} (b : Body (s := s) code back f) (x : Hit s) (seen : List Nat) : Prop :=
  match x.last with | none => b.entry ∈ seen | some r => b.marked r seen

theorem back_correct {code : Array NFA.Node} {back out : Nat} {f : Meaning s}
    (body : Body code back f) (g : Bool)
    (node : code[back]? = some (if g then .split body.entry out else .split out body.entry))
    (bounded : back < code.size) (initial : Slots s)
    (x : Hit s) (seen : List Nat) (v : Valid code seen) (unseen : back ∉ seen)
    (ready : BodyReady body x seen)
    (P : Hit s → List Nat → Prop) (inv : P x seen)
    (grow : ∀ (x y : Hit s) before after r, P x before → x.last = some r →
      y ∈ (f x.stop (some r)).leaves → x.stop < y.stop → y.last.isSome →
      Fresh (fun j => ¬ body.region j) after → P {y with writes := x.writes ++ y.writes} after)
    (K : Hit s → Tree (s.Pos × Slots s))
    (exit : ∀ x seen, Valid code seen → back ∉ seen → BodyReady body x seen → P x seen →
      run code out x.stop (back :: seen) (replay initial x.writes) = K x) :
    run code back x.stop seen (replay initial x.writes) = (evalLoopTail g f x).bind K := by
  rw [run_split node v unseen bounded, evalLoopTail]
  change _ = (fork g _ (.done x)).bind K
  rw [bind_fork, Tree.bind, ← exit x seen v unseen ready inv]
  congr 1
  generalize hx : x.last = m
  cases m with
  | none =>
    have h : body.entry ∈ seen := by simpa [BodyReady,hx] using ready
    rw [run_seen _ _ _ _ _ (List.mem_cons_of_mem _ h), Tree.bind]
  | some r =>
    have h : body.marked r seen := by simpa [BodyReady,hx] using ready
    have h' : body.marked r (back :: seen) := by
      apply body.markedOutside _ h
      intro j hj
      have ne : j ≠ back := fun he => body.backOutside (he ▸ hj)
      simp [ne]
    rw [bind_assoc]
    apply body.correct _ _ _ _ (valid_cons v unseen bounded) h'
    intro y hy after va post
    rcases post with ⟨eq,_,_,pres⟩|⟨lt,r',mark,marked,clean⟩
    · have hm : back ∈ after := (pres back body.backOutside).mpr (by simp)
      rw [run_seen _ _ _ _ _ hm, dite_eq_right (by rw [eq]; simp [String.Pos.lt_iff, String.Pos.Raw.lt_iff]), Tree.bind]
    · have un : back ∉ after := fun hh => clean _ hh body.backOutside
      have rd : BodyReady body y after := by simpa [BodyReady,mark] using marked
      rw [dite_eq_left lt, ← replay_append]
      apply back_correct body g node bounded initial {y with writes := x.writes ++ y.writes}
        after va un rd P (grow x y seen after r inv hx hy lt (by simp [mark]) clean) grow K exit
termination_by x.stop
decreasing_by exact lt


theorem run_eps {code : Array NFA.Node} {pc next : Nat} {p : s.Pos} {seen} {slots : Slots s}
    (nd : code[pc]? = some (.epsilon next)) (v : Valid code seen)
    (fresh : pc ∉ seen) (bounded : pc < code.size) :
    run code pc p seen slots = run code next p (pc :: seen) slots := by
  obtain ⟨nodup,bounds,lt⟩ := budget_cons p fresh bounded v.1 v.2
  unfold run
  cases hb : budget code.size p seen with
  | zero => omega
  | succ n =>
    have h := Nat.le_of_lt_succ (hb ▸ lt)
    simpa [explore, fresh, nd] using explore_stable (pc := next) (slots := slots) h (Nat.le_refl _) nodup bounds


def Post (I : Region) (entry : Nat) (marked : ConsumePath → List Nat → Prop)
    (p : s.Pos) (seen : List Nat) (x : Hit s) (after : List Nat) : Prop :=
  (x.stop = p ∧ x.last = none ∧ entry ∈ after ∧ Outside I seen after) ∨
  (p < x.stop ∧ ∃ r, x.last = some r ∧ marked r after ∧ Fresh (fun j => ¬ I j) after)

theorem run_done {code : Array NFA.Node} {out : Nat} {seen : List Nat} {p : s.Pos} {slots : Slots s}
    (node : code[out]? = some .done) (fr : out ∉ seen) :
    run code out p seen slots = .done (p, slots) := by
  unfold run
  cases hb : budget code.size p seen with
  | zero => unfold budget at hb; omega
  | succ n => simp [explore, node, fr]


end Regex.Data.Expr.Ordered.Direct