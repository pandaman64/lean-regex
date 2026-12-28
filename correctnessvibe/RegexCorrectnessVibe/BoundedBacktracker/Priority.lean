module

public section

namespace Regex.Backtracker.Priority

set_option autoImplicit true

variable {K T : Type}

/-- The ordering and payloads are retained in the stack, but only keys are memoized. -/
inductive Run (key : T → K) (accept : K → Bool) (children : T → List T) :
    (K → Prop) → List T → Option T → (K → Prop) → Prop where
  | empty : Run key accept children seen [] none seen
  | skip (hit : seen (key t)) (tail : Run key accept children seen ts out final) :
      Run key accept children seen (t :: ts) out final
  | found (fresh : ¬ seen (key t)) (yes : accept (key t) = true) :
      Run key accept children seen (t :: ts) (some t) (fun k => k = key t ∨ seen k)
  | step (fresh : ¬ seen (key t)) (no : accept (key t) = false)
      (tail : Run key accept children (fun k => k = key t ∨ seen k) (children t ++ ts) out final) :
      Run key accept children seen (t :: ts) out final

/-- Recursive presentation of the same global search, exposing the active ancestors. -/
inductive Batch (key : T → K) (accept : K → Bool) (children : T → List T) :
    (K → Prop) → List T → Option T → (K → Prop) → Prop where
  | empty : Batch key accept children seen [] none seen
  | skip (hit : seen (key t)) (tail : Batch key accept children seen ts out final) :
      Batch key accept children seen (t :: ts) out final
  | found (fresh : ¬ seen (key t)) (yes : accept (key t) = true) :
      Batch key accept children seen (t :: ts) (some t) (fun k => k = key t ∨ seen k)
  | descend (fresh : ¬ seen (key t)) (no : accept (key t) = false)
      (head : Batch key accept children (fun k => k = key t ∨ seen k) (children t) (some winner) final) :
      Batch key accept children seen (t :: ts) (some winner) final
  | resume (fresh : ¬ seen (key t)) (no : accept (key t) = false)
      (head : Batch key accept children (fun k => k = key t ∨ seen k) (children t) none mid)
      (tail : Batch key accept children mid ts out final) :
      Batch key accept children seen (t :: ts) out final

variable {key : T → K} {accept : K → Bool} {children : T → List T}

theorem Batch.split {seen l r out final}
    (run : Batch key accept children seen (l ++ r) out final) :
    (∃ t, out = some t ∧ Batch key accept children seen l (some t) final) ∨
    (∃ mid, Batch key accept children seen l none mid ∧ Batch key accept children mid r out final) := by
  induction l generalizing seen out final with
  | nil => exact .inr ⟨seen, .empty, run⟩
  | cons t l ih =>
    cases run with
    | skip hit tail =>
      rcases ih tail with ⟨w, eq, first⟩ | ⟨mid, first, last⟩
      · exact .inl ⟨w, eq, .skip hit first⟩
      · exact .inr ⟨mid, .skip hit first, last⟩
    | found fresh yes => exact .inl ⟨t, rfl, .found fresh yes⟩
    | descend fresh no head => exact .inl ⟨_, rfl, .descend fresh no head⟩
    | resume fresh no head tail =>
      rcases ih tail with ⟨w, eq, first⟩ | ⟨mid, first, last⟩
      · exact .inl ⟨w, eq, .resume fresh no head first⟩
      · exact .inr ⟨mid, .resume fresh no head first, last⟩

theorem Run.toBatch {seen ts out final} (run : Run key accept children seen ts out final) :
    Batch key accept children seen ts out final := by
  induction run with
  | empty => exact .empty
  | skip hit _ ih => exact .skip hit ih
  | found fresh yes => exact .found fresh yes
  | step fresh no _ ih =>
    rcases ih.split with ⟨w, rfl, first⟩ | ⟨mid, first, last⟩
    · exact .descend fresh no first
    · exact .resume fresh no first last

theorem Batch.mono {seen ts out final} (run : Batch key accept children seen ts out final) :
    ∀ k, seen k → final k := by
  induction run with
  | empty => exact fun _ h => h
  | skip _ _ ih => exact ih
  | found => exact fun _ h => .inr h
  | descend _ _ _ ih => exact fun k h => ih k (.inr h)
  | resume _ _ _ _ ih₁ ih₂ => exact fun k h => ih₂ k (ih₁ k (.inr h))

theorem Batch.pending {seen ts final} (run : Batch key accept children seen ts none final) :
    ∀ t ∈ ts, final (key t) := by
  induction ts generalizing seen final with
  | nil => simp
  | cons t ts ih =>
    cases run with
    | skip hit tail =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact tail.mono _ hit
      · exact ih tail _ h
    | resume _ _ head tail =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | h
      · exact tail.mono _ (head.mono _ (.inl rfl))
      · exact ih tail _ h

/-- Finished keys cannot accept, and all their successors have already been seen.
Unfinished keys are ancestors of the current batch, so the local search forbids them. -/
structure Covered (key : T → K) (accept : K → Bool) (children : T → List T)
    (active : List K) (seen : K → Prop) : Prop where
  active_seen : ∀ k ∈ active, seen k
  no_accept : ∀ k, seen k → k ∉ active → accept k = false
  closed : ∀ t, seen (key t) → key t ∉ active → ∀ u ∈ children t, seen (key u)

/-- The concrete payload cannot change which successor keys are available. -/
def RespectsKey (key : T → K) (children : T → List T) : Prop := ∀ t t', key t = key t' →
  ∀ u ∈ children t, ∃ u' ∈ children t', key u = key u'

section Coverage

variable {active : List K} {seen : K → Prop}

theorem Covered.enter (inv : Covered key accept children active seen) (t : T) :
    Covered key accept children (key t :: active) (fun k => k = key t ∨ seen k) := by
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with h | h
    · exact .inl h
    · exact .inr (inv.active_seen k h)
  · intro k hk ha
    rcases hk with rfl | hk
    · exact (ha (by simp)).elim
    · exact inv.no_accept k hk (fun h => ha (List.mem_cons_of_mem _ h))
  · intro u hu ha v hv
    rcases hu with he | hu
    · exact (ha (by simp [he])).elim
    · exact .inr (inv.closed u hu (fun h => ha (List.mem_cons_of_mem _ h)) v hv)

theorem Covered.leave {mid : K → Prop} {t : T}
    (inv : Covered key accept children (key t :: active) mid)
    (stable : RespectsKey key children) (no : accept (key t) = false)
    (pending : ∀ u ∈ children t, mid (key u)) : Covered key accept children active mid := by
  constructor
  · intro k hk
    exact inv.active_seen k (List.mem_cons_of_mem _ hk)
  · intro k hk ha
    by_cases h : k = key t
    · simpa [h] using no
    · exact inv.no_accept k hk (by simp [h, ha])
  · intro u hu ha v hv
    by_cases h : key u = key t
    · obtain ⟨w, hw, eq⟩ := stable u t h v hv
      exact eq ▸ pending w hw
    · exact inv.closed u hu (by simp [h, ha]) v hv

end Coverage

private theorem seen_insert_eq {seen : K → Prop} {k : K} (hit : seen k) :
    (fun j => j = k ∨ seen j) = seen := by
  funext j
  exact propext ⟨fun h => h.elim (fun eq => eq.symm ▸ hit) id, Or.inr⟩

/-- Path-local DFS, using one history shared by the roots of a batch. -/
inductive Local (key : T → K) (accept : K → Bool) (children : T → List T) :
    List K → List T → Option T → Prop where
  | empty : Local key accept children active [] none
  | skip (hit : key t ∈ active) (tail : Local key accept children active ts out) :
      Local key accept children active (t :: ts) out
  | found (fresh : key t ∉ active) (yes : accept (key t) = true) :
      Local key accept children active (t :: ts) (some t)
  | descend (fresh : key t ∉ active) (no : accept (key t) = false)
      (head : Local key accept children (key t :: active) (children t) (some winner)) :
      Local key accept children active (t :: ts) (some winner)
  | resume (fresh : key t ∉ active) (no : accept (key t) = false)
      (head : Local key accept children (key t :: active) (children t) none)
      (tail : Local key accept children active ts out) :
      Local key accept children active (t :: ts) out

theorem Local.deterministic {active ts a b} (one : Local key accept children active ts a)
    (two : Local key accept children active ts b) : a = b := by
  induction one generalizing b with
  | empty => cases two; rfl
  | skip hit tail ih => cases two <;> first | contradiction | exact ih (by assumption)
  | found fresh yes => cases two <;> first | contradiction | rfl | simp_all
  | descend fresh no head ih =>
    cases two with
    | skip => contradiction
    | found => simp_all
    | descend _ _ other => exact ih other
    | resume _ _ other _ => cases ih other
  | resume fresh no head tail ih₁ ih₂ =>
    cases two with
    | skip => contradiction
    | found => simp_all
    | descend _ _ other => cases ih₁ other
    | resume _ _ _ other => exact ih₂ other

/-- In a covered region a path-local run from already visited roots cannot succeed. -/
theorem Local.covered_failure {active ts out} (run : Local key accept children active ts out)
    (inv : Covered key accept children active seen) (pending : ∀ t ∈ ts, seen (key t)) : out = none := by
  induction run with
  | empty => rfl
  | skip _ _ ih => exact ih inv (fun t ht => pending t (List.mem_cons_of_mem _ ht))
  | found fresh yes =>
    have no := inv.no_accept _ (pending _ (by simp)) fresh
    simp_all
  | @descend active t winner ts fresh no head ih =>
    have ht := pending t (by simp)
    have inner : Covered key accept children (key t :: active) seen :=
      seen_insert_eq ht ▸ inv.enter t
    exact ih inner (inv.closed t ht fresh)
  | resume _ _ _ _ _ ih => exact ih inv (fun t ht => pending t (List.mem_cons_of_mem _ ht))

/-- Failed visits are retained as a closed, non-accepting region. -/
theorem Batch.covered_of_failure {seen ts out final}
    (run : Batch key accept children seen ts out final)
    (stable : RespectsKey key children) (failure : out = none)
    (inv : Covered key accept children active seen) : Covered key accept children active final := by
  induction run generalizing active with
  | empty => exact inv
  | skip _ _ ih => exact ih failure inv
  | found => cases failure
  | descend => cases failure
  | resume fresh no head tail ih₁ ih₂ =>
    exact ih₂ failure ((ih₁ rfl (inv.enter _)).leave stable no head.pending)

/-- The shared set does not change the first accepting thread, including its payload. -/
theorem Batch.eq_local {seen ts out final} (run : Batch key accept children seen ts out final)
    (stable : RespectsKey key children) (inv : Covered key accept children active seen)
    {other : Option T} (localRun : Local key accept children active ts other) : out = other := by
  induction run generalizing active other with
  | empty => cases localRun; rfl
  | skip hit tail ih =>
    cases localRun with
    | skip _ rest => exact ih inv rest
    | found fresh yes =>
      have no := inv.no_accept _ hit fresh
      simp_all
    | descend fresh _ head =>
      cases head.covered_failure (seen_insert_eq hit ▸ inv.enter _) (inv.closed _ hit fresh)
    | resume _ _ _ rest => exact ih inv rest
  | found fresh yes =>
    cases localRun with
    | skip hit _ => exact (fresh (inv.active_seen _ hit)).elim
    | found => rfl
    | descend _ no _ => simp_all
    | resume _ no _ _ => simp_all
  | descend fresh no head ih =>
    cases localRun with
    | skip hit _ => exact (fresh (inv.active_seen _ hit)).elim
    | found _ yes => simp_all
    | descend _ _ inner => exact ih (inv.enter _) inner
    | resume _ _ inner _ => cases ih (inv.enter _) inner
  | resume fresh no head tail ih₁ ih₂ =>
    cases localRun with
    | skip hit _ => exact (fresh (inv.active_seen _ hit)).elim
    | found _ yes => simp_all
    | descend _ _ inner => cases ih₁ (inv.enter _) inner
    | resume _ _ inner rest =>
      exact ih₂ ((head.covered_of_failure stable rfl (inv.enter _)).leave stable no head.pending) rest

theorem Run.eq_local {seen ts out final} (run : Run key accept children seen ts out final)
    (stable : RespectsKey key children) (inv : Covered key accept children active seen)
    {other : Option T} (localRun : Local key accept children active ts other) : out = other :=
  run.toBatch.eq_local stable inv localRun

theorem Run.covered_of_failure {seen ts final} (run : Run key accept children seen ts none final)
    (stable : RespectsKey key children) (inv : Covered key accept children active seen) :
    Covered key accept children active final :=
  run.toBatch.covered_of_failure stable rfl inv

end Regex.Backtracker.Priority

end
