module

public import RegexCorrectnessVibe.OrderedFuel

/-!
# Ordered epsilon closure and priority preservation

This layer has no VM search state. It relates shared-seen worklists to
path-local DFS, first for abstract continuations and then across a character.
-/

open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

private theorem isSome_choice {α : Type} (a b : Option α) :
    (a <|> b).isSome = (a.isSome || b.isSome) := by cases a <;> rfl

/-- Full capture state retained by ordered search. Writes only affect the
payload, not whether a suffix succeeds. -/
theorem explore_isSome_slots {s : String} (code : Array Control) (fuel pc : Nat)
    (p : Pos s) (seen : List Nat) (a b : Slots s) :
    (explore code fuel pc p seen a).first.isSome = (explore code fuel pc p seen b).first.isSome := by
  induction fuel generalizing pc p seen a b with
  | zero => rfl
  | succ fuel ih =>
    by_cases hv : pc ∈ seen
    · simp [explore, hv, Linden.Tree.first]
    cases h : code[pc]? with
    | none => simp [explore, hv, h, Linden.Tree.first]
    | some node =>
      cases node <;> simp only [explore, hv, ite_false, h, Linden.Tree.first, isSome_choice] <;> try rfl
      · exact ih _ _ _ _ _
      · rw [ih _ _ _ a b, ih _ _ _ a b]
      · split <;> first | exact ih _ _ _ _ _ | rfl
      · split
        next hp => split <;> first | exact ih _ _ _ _ _ | rfl
        next => rfl
      · split
        next hp => split <;> first | exact ih _ _ _ _ _ | rfl
        next => rfl
      · exact ih _ _ _ _ _

abbrev Thread (s : String) := Nat × Slots s

/-- Observe the first successful continuation in an ordered list of threads.
Each entry here uses the same path history, position and fuel. -/
def firstThread {s : String} (code : Array Control) (fuel : Nat) (p : Pos s) (seen : List Nat) :
    List (Thread s) → Option (Pos s × Slots s)
  | [] => none
  | (pc, caps) :: rest => (explore code fuel pc p seen caps).first <|> firstThread code fuel p seen rest

/-- Removing a later duplicate keeps the *whole* first result, not merely
its endpoint or success bit. The common visited history is essential. -/
theorem firstThread_drop_later {s : String} (code : Array Control) (fuel pc : Nat)
    (p : Pos s) (seen : List Nat) (a b : Slots s) (before between after : List (Thread s)) :
    firstThread code fuel p seen (before ++ (pc, a) :: between ++ (pc, b) :: after) =
      firstThread code fuel p seen (before ++ (pc, a) :: between ++ after) := by
  induction before with
  | nil =>
    simp only [List.nil_append, List.cons_append, firstThread]
    cases ha : (explore code fuel pc p seen a).first with
    | some result => simp
    | none =>
      have hb := explore_isSome_slots code fuel pc p seen a b
      rw [ha] at hb
      have hnone : (explore code fuel pc p seen b).first = none := by
        cases hx : (explore code fuel pc p seen b).first <;> simp_all
      change firstThread code fuel p seen (between ++ (pc, b) :: after) =
        firstThread code fuel p seen (between ++ after)
      induction between with
      | nil => simp [firstThread, hnone]
      | cons t between ih =>
        rcases t with ⟨j, caps⟩
        simp only [List.cons_append, firstThread, ih]
  | cons t before ih =>
    rcases t with ⟨j, caps⟩
    simp only [List.cons_append, firstThread, ih]

/-- SparseSet lookup is not involved in this local correspondence. These
are the ordered epsilon successors before visited-state pruning. -/
def epsilonChildren {s : String} (p : Pos s) (slots : Slots s) : Control → List (Thread s)
  | .jump next => [(next, slots)]
  | .choice l r => [(l, slots), (r, slots)]
  | .anchor a next => if a.test p then [(next, slots)] else []
  | .write i next => [(next, fun j => if j = i then some p else slots j)]
  | _ => []

def Control.isAccept : Control → Bool
  | .accept => true
  | _ => false

def Control.onFrontier : Control → Bool
  | .accept | .char .. | .classes .. => true
  | _ => false

/-- Ordered epsilon-worklist semantics with the consuming frontier and
accept markers retained. -/
inductive ClosureFrameRun {s : String} (code : Array Control) (p : Pos s) :
    (Nat → Prop) → Option (Slots s) → List (Thread s) → List (Thread s) →
    (Nat → Prop) → Option (Slots s) → List (Thread s) → Prop where
  | done (seen : Nat → Prop) (matched : Option (Slots s)) (ready : List (Thread s)) :
    ClosureFrameRun code p seen matched ready [] seen matched ready
  | skip {seen matched ready pc slots rest seen' matched' ready'} (h : seen pc)
      (tail : ClosureFrameRun code p seen matched ready rest seen' matched' ready') :
    ClosureFrameRun code p seen matched ready ((pc, slots) :: rest) seen' matched' ready'
  | visit {seen matched ready pc slots rest seen' matched' ready' inst} (h : ¬seen pc)
      (atPC : code[pc]? = some inst)
      (tail : ClosureFrameRun code p (fun i => i = pc ∨ seen i)
        (if inst.isAccept then matched <|> some slots else matched)
        (ready ++ if inst.onFrontier then [(pc, slots)] else [])
        (epsilonChildren p slots inst ++ rest) seen' matched' ready') :
    ClosureFrameRun code p seen matched ready ((pc, slots) :: rest) seen' matched' ready'

/-- The worklist determines the winning slots and the entire ordered frontier. -/
theorem ClosureFrameRun.deterministic {s : String} {code : Array Control} {p : Pos s}
    {seen matched ready pending end₁ end₂ out₁ out₂ ready₁ ready₂}
    (left : ClosureFrameRun code p seen matched ready pending end₁ out₁ ready₁)
    (right : ClosureFrameRun code p seen matched ready pending end₂ out₂ ready₂) :
    end₁ = end₂ ∧ out₁ = out₂ ∧ ready₁ = ready₂ := by
  induction left generalizing end₂ out₂ ready₂ with
  | done => cases right; exact ⟨rfl, rfl, rfl⟩
  | skip h tail ih =>
    cases right with
    | skip _ r => exact ih r
    | visit hn _ _ => contradiction
  | visit hn atPC tail ih =>
    cases right with
    | skip h _ => contradiction
    | visit _ atPC' r =>
      have same := Option.some.inj (atPC.symm.trans atPC')
      cases same
      exact ih r

/-- The graph transition at a consuming control, before epsilon closure. -/
def Control.consumeTarget {s : String} (p : Pos s) (ne : p ≠ s.endPos) : Control → Option Nat
  | .char c k => if p.get ne = c then some k else none
  | .classes cs k => if p.get ne ∈ cs then some k else none
  | _ => none

/-- The first successful entry in a frontier, for an arbitrary continuation. -/
def frameFirst {s : String} {α : Type} (k : Thread s → Option α) : List (Thread s) → Option α
  | [] => none
  | t :: ts => k t <|> frameFirst k ts

theorem frameFirst_append {s : String} {α : Type} (k : Thread s → Option α)
    (l r : List (Thread s)) : frameFirst k (l ++ r) = (frameFirst k l <|> frameFirst k r) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.cons_append, frameFirst, ih]
    cases k t <;> rfl

theorem frameFirst_eq_none {s : String} {α : Type} {k : Thread s → Option α}
    {l : List (Thread s)} : frameFirst k l = none ↔ ∀ t ∈ l, k t = none := by
  induction l with
  | nil => simp [frameFirst]
  | cons t l ih =>
    simp only [frameFirst, List.mem_cons, forall_eq_or_imp, ← ih]
    cases k t <;> simp

/-- Evaluate one position using path-local cycle guards. The supplied
continuation interprets accept and consuming controls, not epsilon edges. -/
def epsilonFirst {s : String} {α : Type} (code : Array Control) (p : Pos s)
    (k : Thread s → Option α) : Nat → List Nat → Thread s → Option α
  | 0, _, _ => none
  | fuel + 1, localSeen, t =>
    if t.1 ∈ localSeen then none else
      match code[t.1]? with
      | none => none
      | some inst =>
        if inst.onFrontier then k t else
          frameFirst (epsilonFirst code p k fuel (t.1 :: localSeen)) (epsilonChildren p t.2 inst)

/-- During epsilon DFS, `active` contains the unfinished ancestors. Only
finished states need coverage: their successors were seen and their boundary
threads are represented in `ready`. -/
structure FrontierCoverage {s : String} (code : Array Control) (p : Pos s)
    (active : List Nat) (seen : Nat → Prop) (ready : List (Thread s)) : Prop where
  active_seen : ∀ pc ∈ active, seen pc
  children_seen : ∀ {pc inst} (slots : Slots s), seen pc → pc ∉ active →
    code[pc]? = some inst → ∀ t ∈ epsilonChildren p slots inst, seen t.1
  boundary_ready : ∀ {pc inst}, seen pc → pc ∉ active → code[pc]? = some inst →
    inst.onFrontier = true → ∃ slots, (pc, slots) ∈ ready

/-- If the accumulated frontier has no successful continuation, another
path-local visit to any shared-seen control cannot produce one. Capture
independence is required only for failure, not for the result payload. -/
theorem FrontierCoverage.covered_failure {s : String} {α : Type} {code : Array Control}
    {p : Pos s} {active seen ready} (inv : FrontierCoverage code p active seen ready)
    (k : Thread s → Option α)
    (sameFailure : ∀ pc a b, k (pc, a) = none → k (pc, b) = none)
    (dead : frameFirst k ready = none) (fuel : Nat) {t : Thread s} (ht : seen t.1) :
    epsilonFirst code p k fuel active t = none := by
  induction fuel generalizing active t with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : t.1 ∈ active
    · simp [epsilonFirst, h]
    cases hi : code[t.1]? with
    | none => simp [epsilonFirst, h, hi]
    | some inst =>
      simp only [epsilonFirst, ite_eq_right h, hi]
      split
      next hb =>
        obtain ⟨caps, hm⟩ := inv.boundary_ready ht h hi hb
        exact sameFailure t.1 caps t.2 (frameFirst_eq_none.mp dead _ hm)
      next _ =>
        apply frameFirst_eq_none.mpr
        intro child hc
        have inv' : FrontierCoverage code p (t.1 :: active) seen ready := by
          constructor
          · intro pc hp
            rcases List.mem_cons.mp hp with he | he
            · exact he.symm ▸ ht
            · exact inv.active_seen pc he
          · intro pc inst caps hs ha hi t' hm
            exact inv.children_seen caps hs (fun ha' => ha (List.mem_cons_of_mem _ ha')) hi t' hm
          · intro pc inst hs ha hi hb
            exact inv.boundary_ready hs (fun ha' => ha (List.mem_cons_of_mem _ ha')) hi hb
        exact ih inv' (inv.children_seen t.2 ht h hi child hc)

/-- The same closure traversal with the recursive call on a node's children
separated from the call on its siblings. This exposes the lifetime of a DFS
ancestor without changing the order or the capture states. -/
inductive ClosureBatch {s : String} (code : Array Control) (p : Pos s) :
    (Nat → Prop) → List (Thread s) → List (Thread s) → (Nat → Prop) → List (Thread s) → Prop where
  | done (seen ready) : ClosureBatch code p seen ready [] seen ready
  | skip {seen ready t rest seen' ready'} (hit : seen t.1)
      (tail : ClosureBatch code p seen ready rest seen' ready') :
      ClosureBatch code p seen ready (t :: rest) seen' ready'
  | visit {seen ready t rest inst seen₁ ready₁ seen₂ ready₂} (fresh : ¬seen t.1)
      (atPC : code[t.1]? = some inst)
      (children : ClosureBatch code p (fun pc => pc = t.1 ∨ seen pc)
        (ready ++ if inst.onFrontier then [t] else []) (epsilonChildren p t.2 inst) seen₁ ready₁)
      (siblings : ClosureBatch code p seen₁ ready₁ rest seen₂ ready₂) :
      ClosureBatch code p seen ready (t :: rest) seen₂ ready₂

theorem ClosureBatch.split {s : String} {code : Array Control} {p : Pos s}
    {seen ready l r seen' ready'} (run : ClosureBatch code p seen ready (l ++ r) seen' ready') :
    ∃ mid frame, ClosureBatch code p seen ready l mid frame ∧ ClosureBatch code p mid frame r seen' ready' := by
  induction l generalizing seen ready with
  | nil => exact ⟨seen, ready, .done _ _, run⟩
  | cons head l ih =>
    cases run with
    | skip hit tail =>
      obtain ⟨mid, frame, left, right⟩ := ih tail
      exact ⟨mid, frame, .skip hit left, right⟩
    | visit fresh atPC children siblings =>
      obtain ⟨mid, frame, left, right⟩ := ih siblings
      exact ⟨mid, frame, .visit fresh atPC children left, right⟩

theorem ClosureFrameRun.toBatch {s : String} {code : Array Control} {p : Pos s}
    {seen matched ready pending seen' matched' ready'}
    (run : ClosureFrameRun code p seen matched ready pending seen' matched' ready') :
    ClosureBatch code p seen ready pending seen' ready' := by
  induction run with
  | done => exact .done _ _
  | skip hit _ ih => exact .skip hit ih
  | visit fresh atPC _ ih =>
    obtain ⟨_, _, children, siblings⟩ := ih.split
    exact .visit fresh atPC children siblings

theorem ClosureBatch.seen_mono {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∀ pc, seen pc → seen' pc := by
  induction run with
  | done => exact fun _ h => h
  | skip _ _ ih => exact ih
  | visit _ _ _ _ ih₁ ih₂ => exact fun pc h => ih₂ pc (ih₁ pc (.inr h))

theorem ClosureBatch.pending_seen {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∀ t ∈ pending, seen' t.1 := by
  induction run with
  | done => simp
  | skip hit tail ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact tail.seen_mono _ hit
    · exact ih _ hm
  | visit _ _ children siblings _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact siblings.seen_mono _ (children.seen_mono _ (.inl rfl))
    · exact ih _ hm

theorem ClosureBatch.ready_prefix {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready') :
    ∃ suffix, ready' = ready ++ suffix := by
  induction run with
  | done => exact ⟨[], by simp⟩
  | skip _ _ ih => exact ih
  | @visit _ _ t _ inst _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨suffix₁, h₁⟩ := ih₁
    obtain ⟨suffix₂, h₂⟩ := ih₂
    exact ⟨(if inst.onFrontier then [t] else []) ++ suffix₁ ++ suffix₂, by
      rw [h₂, h₁]; simp only [List.append_assoc]⟩

private theorem FrontierCoverage.push {s : String} {code : Array Control} {p : Pos s}
    {active seen ready} (inv : FrontierCoverage code p active seen ready) (t : Thread s) (inst : Control) :
    FrontierCoverage code p (t.1 :: active) (fun pc => pc = t.1 ∨ seen pc)
      (ready ++ if inst.onFrontier then [t] else []) := by
  constructor
  · intro pc hp
    rcases List.mem_cons.mp hp with h | h
    · exact .inl h
    · exact .inr (inv.active_seen _ h)
  · intro pc op caps hs ha hi child hc
    have hn : pc ≠ t.1 := fun h => ha (List.mem_cons.mpr (.inl h))
    exact .inr (inv.children_seen caps (hs.resolve_left hn) (fun h => ha (List.mem_cons_of_mem _ h)) hi _ hc)
  · intro pc op hs ha hi hb
    have hn : pc ≠ t.1 := fun h => ha (List.mem_cons.mpr (.inl h))
    obtain ⟨caps, hm⟩ := inv.boundary_ready (hs.resolve_left hn) (fun h => ha (List.mem_cons_of_mem _ h)) hi hb
    exact ⟨caps, List.mem_append_left _ hm⟩

private theorem epsilonChildren_pc {s : String} (p : Pos s) (inst : Control) (a b : Slots s)
    {t : Thread s} (hm : t ∈ epsilonChildren p a inst) :
    ∃ u ∈ epsilonChildren p b inst, u.1 = t.1 := by
  cases inst <;> simp_all [epsilonChildren]
  · rcases hm with h | h <;> subst t <;> simp

private theorem FrontierCoverage.pop {s : String} {code : Array Control} {p : Pos s}
    {active ready ready'} {seen seen' : Nat → Prop} {t : Thread s} {inst : Control}
    (atPC : code[t.1]? = some inst)
    (inv : FrontierCoverage code p (t.1 :: active) seen' ready')
    (run : ClosureBatch code p (fun pc => pc = t.1 ∨ seen pc)
      (ready ++ if inst.onFrontier then [t] else []) (epsilonChildren p t.2 inst) seen' ready') :
    FrontierCoverage code p active seen' ready' := by
  constructor
  · exact fun pc h => inv.active_seen pc (List.mem_cons_of_mem _ h)
  · intro pc op caps hs ha hi child hc
    by_cases hp : pc = t.1
    · have he : op = inst := Option.some.inj (hi.symm.trans (hp ▸ atPC))
      subst op
      obtain ⟨u, hu, eq⟩ := epsilonChildren_pc p inst caps t.2 hc
      exact eq ▸ run.pending_seen u hu
    · exact inv.children_seen caps hs (fun h => (List.mem_cons.mp h).elim hp ha) hi child hc
  · intro pc op hs ha hi hb
    by_cases hp : pc = t.1
    · have he : op = inst := Option.some.inj (hi.symm.trans (hp ▸ atPC))
      subst op
      obtain ⟨suffix, h⟩ := run.ready_prefix
      refine ⟨t.2, ?_⟩
      rw [h, ite_eq_left hb]
      apply List.mem_append_left
      apply List.mem_append_right
      simp [hp]
    · exact inv.boundary_ready hs (fun h => (List.mem_cons.mp h).elim hp ha) hi hb

/-- A whole batch appends the same first result as path-local DFS, even
though it prunes against a shared set. The already accumulated frontier is
part of the observation, so a later visit need not agree in isolation. -/
theorem ClosureBatch.preserves_first {s : String} {α : Type} {code : Array Control}
    {p : Pos s} {seen ready pending seen' ready'}
    (run : ClosureBatch code p seen ready pending seen' ready')
    (k : Thread s → Option α)
    (sameFailure : ∀ pc a b, k (pc, a) = none → k (pc, b) = none)
    {active : List Nat} {fuel : Nat} (inv : FrontierCoverage code p active seen ready)
    (distinct : active.Nodup) (bounded : ∀ j ∈ active, j < code.size)
    (budget : code.size + 1 ≤ fuel + active.length) :
    FrontierCoverage code p active seen' ready' ∧
      frameFirst k ready' = (frameFirst k ready <|> frameFirst (epsilonFirst code p k fuel active) pending) := by
  have assoc (a b c : Option α) : ((a <|> b) <|> c) = (a <|> (b <|> c)) := by cases a <;> rfl
  induction run generalizing active fuel with
  | done => exact ⟨inv, by simp [frameFirst]⟩
  | @skip seen ready t rest seen' ready' hit tail ih =>
    obtain ⟨cov, eq⟩ := ih inv distinct bounded budget
    refine ⟨cov, ?_⟩
    rw [eq, frameFirst]
    cases hf : frameFirst k ready with
    | none => rw [inv.covered_failure k sameFailure hf fuel hit]; rfl
    | some a => rfl
  | @visit seen ready t rest inst seen₁ ready₁ seen₂ ready₂ fresh atPC children siblings ih₁ ih₂ =>
    have ha : t.1 ∉ active := fun h => fresh (inv.active_seen _ h)
    have hb : t.1 < code.size := (Array.getElem?_eq_some_iff.mp atPC).choose
    have nd : (t.1 :: active).Nodup := List.nodup_cons.mpr ⟨ha, distinct⟩
    have bd : ∀ j ∈ t.1 :: active, j < code.size := by
      intro j hj
      rcases List.mem_cons.mp hj with h | h
      · exact h ▸ hb
      · exact bounded _ h
    have hlen : (t.1 :: active).length ≤ code.size := by
      rw [← List.length_range (n := code.size)]
      exact nd.length_le_of_subset (fun j hj => List.mem_range.mpr (bd j hj))
    cases fuel with
    | zero => simp at budget hlen; omega
    | succ n =>
      have nb : code.size + 1 ≤ n + (t.1 :: active).length := by simp at *; omega
      obtain ⟨cov₁, eq₁⟩ := ih₁ (inv.push t inst) nd bd nb
      obtain ⟨cov₂, eq₂⟩ := ih₂ (cov₁.pop atPC children) distinct bounded budget
      refine ⟨cov₂, ?_⟩
      rw [eq₂, eq₁, frameFirst_append]
      simp only [frameFirst, epsilonFirst, ite_eq_right ha, atPC, assoc]
      by_cases hf : inst.onFrontier = true
      · have he : epsilonChildren p t.2 inst = [] := by cases inst <;> simp_all [Control.onFrontier, epsilonChildren]
        simp only [ite_eq_left hf, he, frameFirst, assoc]
        cases k t <;> rfl
      · simp only [ite_eq_right hf, frameFirst]
        cases frameFirst k ready <;> rfl

private def acceptAt {s : String} (code : Array Control) (p : Pos s) (t : Thread s) : Option (Pos s × Slots s) :=
  if (code[t.1]?).any Control.isAccept then some (p, t.2) else none

private theorem ClosureFrameRun.accept_eq {s : String} {code : Array Control}
    {p : Pos s} {seen matched ready pending seen' matched' ready'}
    (run : ClosureFrameRun code p seen matched ready pending seen' matched' ready')
    (eq : frameFirst (acceptAt code p) ready = matched.map fun h => (p, h)) :
    frameFirst (acceptAt code p) ready' = matched'.map fun h => (p, h) := by
  induction run with
  | done => exact eq
  | skip _ _ ih => exact ih eq
  | @visit _ matched _ _ _ _ _ _ _ inst _ atPC _ ih =>
    apply ih
    rw [frameFirst_append, eq]
    cases inst <;> cases matched <;>
      simp [Control.isAccept, Control.onFrontier, frameFirst, acceptAt, atPC]

/-- The continuation of a frontier thread, using a new path history and a
sufficient fuel budget if it advances the input. -/
def resumeFrame {s : String} (code : Array Control) (p : Pos s) (t : Thread s) :
    Option (Pos s × Slots s) :=
  if (code[t.1]?).any Control.isAccept then some (p, t.2) else
    if h : p ≠ s.endPos then
      ((code[t.1]?).bind (Control.consumeTarget p h)).bind fun pc =>
        (explore code (budget code.size (p.next h) []) pc (p.next h) [] t.2).first
    else none

theorem resumeFrame_sameFailure {s : String} (code : Array Control) (p : Pos s)
    (pc : Nat) (a b : Slots s) : resumeFrame code p (pc, a) = none → resumeFrame code p (pc, b) = none := by
  unfold resumeFrame
  split
  · simp
  · split
    next h =>
      cases (code[pc]?).bind (Control.consumeTarget p h) with
      | none => simp
      | some j =>
        have hs := explore_isSome_slots code (budget code.size (p.next h) []) j (p.next h) [] a b
        simp only [Option.bind_some]
        cases h₁ : (explore code (budget code.size (p.next h) []) j (p.next h) [] a).first <;>
          cases h₂ : (explore code (budget code.size (p.next h) []) j (p.next h) [] b).first <;>
            simp_all
    · simp

/-- Split the DFS at its first consuming or accepting boundary. -/
theorem epsilonFirst_resume_eq_explore {s : String} {code : Array Control} {p : Pos s}
    {fuel : Nat} {seen : List Nat} {t : Thread s} (enough : budget code.size p seen ≤ fuel)
    (distinct : seen.Nodup) (bounded : ∀ j ∈ seen, j < code.size) :
    epsilonFirst code p (resumeFrame code p) fuel seen t = (explore code fuel t.1 p seen t.2).first := by
  induction fuel generalizing seen t with
  | zero => rfl
  | succ n ih =>
    by_cases hv : t.1 ∈ seen
    · simp [epsilonFirst, explore, hv, Linden.Tree.first]
    cases hi : code[t.1]? with
    | none => simp [epsilonFirst, explore, hv, hi, Linden.Tree.first]
    | some inst =>
      have hb := (Array.getElem?_eq_some_iff.mp hi).choose
      have nd : (t.1 :: seen).Nodup := List.nodup_cons.mpr ⟨hv, distinct⟩
      have bd : ∀ j ∈ t.1 :: seen, j < code.size := by
        intro j hj
        rcases List.mem_cons.mp hj with eq | hm
        · exact eq ▸ hb
        · exact bounded _ hm
      have len : (t.1 :: seen).length ≤ code.size := by
        rw [← List.length_range (n := code.size)]
        exact nd.length_le_of_subset (fun j hj => List.mem_range.mpr (bd j hj))
      have nb : budget code.size p (t.1 :: seen) ≤ n := by
        simp only [budget, List.length_cons] at len enough ⊢
        omega
      have stay (u : Thread s) := ih (seen := t.1 :: seen) (t := u) nb nd bd
      have advance (h : p ≠ s.endPos) (j : Nat) :
          explore code (budget code.size (p.next h) []) j (p.next h) [] t.2 =
          explore code n j (p.next h) [] t.2 := by
        have hlt : Linden.remaining (p.next h) + 1 ≤ Linden.remaining p := bytes_next_lt h
        have hmul := Nat.mul_le_mul_right (code.size + 1) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        apply explore_stable (Nat.le_refl _) _ (by simp) (by simp)
        simp only [budget, List.length_nil, Nat.sub_zero] at enough ⊢
        omega
      cases inst <;> simp [epsilonFirst, explore, hv, hi, Linden.Tree.first, Control.onFrontier,
        epsilonChildren, resumeFrame, frameFirst, stay, Control.isAccept]
      · split <;> simp [frameFirst, stay, Linden.Tree.first]
      · by_cases hp : p = s.endPos <;> simp [hp, Control.consumeTarget, Linden.Tree.first, advance]
        split <;> simp_all [Linden.Tree.first]
      · by_cases hp : p = s.endPos <;> simp [hp, Control.consumeTarget, Linden.Tree.first, advance]
        split <;> simp_all [Linden.Tree.first]

/-- A full epsilon batch preserves DFS priority with the concrete
character-consuming continuation, at any input position. -/
theorem ClosureBatch.preserves_resume {s : String} {code : Array Control} {p : Pos s}
    {seen ready pending seen' ready'} (run : ClosureBatch code p seen ready pending seen' ready')
    (inv : FrontierCoverage code p [] seen ready) :
    FrontierCoverage code p [] seen' ready' ∧
    frameFirst (resumeFrame code p) ready' =
      (frameFirst (resumeFrame code p) ready <|> firstThread code (budget code.size p []) p [] pending) := by
  have enough : code.size + 1 ≤ budget code.size p [] + ([] : List Nat).length := by simp [budget]
  obtain ⟨cov, eq⟩ := run.preserves_first (resumeFrame code p) (resumeFrame_sameFailure code p)
    inv (by simp) (by simp) enough
  have same (ts : List (Thread s)) :
      frameFirst (epsilonFirst code p (resumeFrame code p) (budget code.size p []) []) ts =
        firstThread code (budget code.size p []) p [] ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rcases t with ⟨pc, slots⟩
      simp only [frameFirst, firstThread]
      rw [epsilonFirst_resume_eq_explore (Nat.le_refl _) (by simp) (by simp), ih]

  exact ⟨cov, by rw [eq, same]⟩

private theorem resume_some_of_accept {s : String} {code : Array Control} {p : Pos s}
    {ts : List (Thread s)} (h : (frameFirst (acceptAt code p) ts).isSome) :
    (frameFirst (resumeFrame code p) ts).isSome := by
  cases hf : frameFirst (resumeFrame code p) ts with
  | some a => rfl
  | none =>
    have ha : frameFirst (acceptAt code p) ts = none := frameFirst_eq_none.mpr (fun t ht => by
      have hr := frameFirst_eq_none.mp hf t ht
      unfold acceptAt
      split
      next h => simp [resumeFrame, h] at hr
      next => rfl)
    simp [ha] at h

private theorem frameFirst_filter {s : String} {α : Type} (k : Thread s → Option α)
    (keep : Thread s → Bool) (ts : List (Thread s)) (drop : ∀ t, keep t = false → k t = none) :
    frameFirst k (ts.filter keep) = frameFirst k ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : keep t with
    | false => simp [h, frameFirst, ih, drop t h]
    | true => simp [h, frameFirst, ih]

private theorem FrontierCoverage.empty {s : String} (code : Array Control) (p : Pos s) :
    FrontierCoverage code p [] (fun _ => False) [] := by constructor <;> simp

end Regex.Data.Expr.Ordered

end
