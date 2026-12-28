module

public import RegexCorrectness.NFA.Semantics.Path

open String (Pos)

public section

namespace Regex.NFA

namespace Compile.ProofData

namespace Group

variable [Group] {s : String} {pos pos' : Pos s} {update}

theorem castFromExpr (path : nfaExpr.Path nfaClose.size nfaExpr.start pos nfaClose.start pos' update) :
  nfa'.Path nfaClose.size nfaExpr.start pos nfaClose.start pos' update := by
  apply path.cast
  intro i _ lt
  exact ⟨Nat.lt_trans lt size_lt_expr', by grind⟩

theorem castToExpr {lb j} (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (path : nfa'.Path lb nfaExpr.start pos j pos' update) :
  nfaExpr.Path lb nfaExpr.start pos j pos' update := by
  have wfExpr := wfExpr wf next_lt
  apply path.cast' wfExpr.start_lt (Nat.le_of_lt size_lt_expr') wfExpr
  intro i _ lt
  grind

end Group

namespace Alternate

variable [Alternate] {s : String} {pos pos' : Pos s} {update}

theorem castFrom₁ (path : nfa₁.Path nfa.size nfa₁.start pos next pos' update) :
  nfa'.Path nfa.size nfa₁.start pos next pos' update := by
  apply path.cast
  intro i _ lt
  exact ⟨Nat.lt_trans lt size_lt₁, by grind⟩

theorem castFrom₂ (path : nfa₂.Path nfa.size nfa₂.start pos next pos' update) :
  nfa'.Path nfa.size nfa₂.start pos next pos' update := by
  apply path.cast
  intro i _ lt
  exact ⟨Nat.lt_trans lt size_lt₂, by grind⟩

theorem castTo₁ (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (path : nfa'.Path nfa.size nfa₁.start pos next pos' update) :
  nfa₁.Path nfa.size nfa₁.start pos next pos' update := by
  have wf₁ := wf₁ wf next_lt
  apply path.cast' wf₁.start_lt (Nat.le_of_lt size_lt₁) wf₁
  intro i _ lt
  grind

theorem castTo₂ {lb} (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (path : nfa'.Path lb nfa₂.start pos next pos' update) :
  nfa₂.Path lb nfa₂.start pos next pos' update := by
  have wf₂ := wf₂ wf next_lt
  apply path.cast' wf₂.start_lt (Nat.le_of_lt size_lt₂) wf₂
  intro i _ lt
  grind

end Alternate

namespace Concat

variable [Concat] {s : String} {pos pos' : Pos s} {update}

theorem castFrom₂ (path : nfa₂.Path nfa.size nfa₂.start pos next pos' update) :
  nfa'.Path nfa.size nfa₂.start pos next pos' update := by
  apply path.cast
  intro i _ lt
  exact ⟨Nat.lt_trans lt size₂_lt, by grind⟩

theorem castTo₂ (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (path : nfa'.Path nfa.size nfa₂.start pos next pos' update) :
  nfa₂.Path nfa.size nfa₂.start pos next pos' update := by
  have wf₂ := wf₂ wf next_lt
  apply path.cast' wf₂.start_lt (Nat.le_of_lt size₂_lt) wf₂
  intro i _ lt
  grind

end Concat

namespace Star

section

variable [Star] {s : String} {pos pos' : Pos s} {update}

theorem castFromExpr (path : nfaExpr.Path nfaPlaceholder.size nfaExpr.start pos nfaPlaceholder.start pos' update) :
  nfa'.Path nfaPlaceholder.size nfaExpr.start pos nfaPlaceholder.start pos' update := by
  apply path.cast
  intro i ge lt
  simp [nfaPlaceholder] at ge
  exact ⟨by grind, by grind⟩

theorem castToExpr (wf : nfa.WellFormed)
  (path : nfa'.Path nfaPlaceholder.size nfaExpr.start pos nfaPlaceholder.start pos' update) :
  nfaExpr.Path nfaPlaceholder.size nfaExpr.start pos nfaPlaceholder.start pos' update := by
  have wfExpr := wfExpr wf
  apply path.cast' wfExpr.start_lt (by grind) wfExpr
  intro i ge lt
  simp [nfaPlaceholder] at ge
  grind

private theorem step_lt_nfaExpr (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  {i j} {update : Option (Nat × Pos s)} (hi : i < nfaExpr.size)
  (step : nfa'.Step nfa.size i pos j pos' update) : j < nfaExpr.size := by
  have get := get i step.lt
  simp only [Nat.not_lt_of_ge step.ge, ↓reduceDIte, hi] at get
  split at get
  next =>
    unfold split at get
    split at get <;> have ⟨_, hj, _, _⟩ := (Step.iff_split get).mp step <;> grind
  next => exact (step.cast get).lt_right (wfExpr wf)

theorem path_iff_of_epsilon {i k : Nat} (lt : i < nfa'.size) (ge : nfa.size ≤ i)
    (eq : nfa'[i] = .epsilon k) (hk : nfa.size ≤ k) (next_lt : next < nfa.size) :
    nfa'.Path nfa.size i pos next pos' update ↔ nfa'.Path nfa.size k pos next pos' update := by
  constructor
  · intro path
    cases path with
    | last step =>
      have ⟨_, h, _, _⟩ := (Step.iff_epsilon eq).mp step
      omega
    | more step rest =>
      obtain ⟨_, rfl, rfl, rfl⟩ := (Step.iff_epsilon eq).mp step
      exact rest
  · intro path
    exact .more ((Step.iff_epsilon eq).mpr ⟨ge, rfl, rfl, rfl⟩) path

end

/-- Changing the initial entry does not affect paths through the shared loop body and backedge. -/
theorem castOptionalTail {s : String} {pos pos' : Pos s} {update} (pd : Star) (wf : pd.nfa.WellFormed) (next_lt : pd.next < pd.nfa.size)
  (path : (pd.nfa.pushRegex pd.next (.loop false pd.greedy pd.e')).Path
    pd.nfa.size (pd.nfa.pushRegex pd.next (.loop false pd.greedy pd.e')).start pos pd.next pos' update) :
  pd.nfa'.Path pd.nfa.size pd.nfaPlaceholder.start pos pd.next pos' update := by
  let optional := Star.intro' pd.nfa pd.next false pd.greedy pd.e'
  change optional.nfa'.Path optional.nfa.size optional.nfa'.start pos optional.next pos' update at path
  have head_lt : optional.nfa'.start < optional.nfa'.size := by grind
  have head_ge : optional.nfa.size ≤ optional.nfa'.start := by grind
  have tail_ge : optional.nfa.size ≤ optional.nfaPlaceholder.start := by grind
  have path : optional.nfa'.Path optional.nfa.size optional.nfaPlaceholder.start pos optional.next pos' update := by
    by_cases hc : pd.e'.mustConsume
    · have eq : optional.nfa'[optional.nfa'.start] = .epsilon optional.nfaPlaceholder.start :=
        optional.get_start.trans (show @entry optional = .epsilon optional.nfaPlaceholder.start by
          change (if pd.e'.mustConsume then .epsilon pd.nfa.size else @split optional) = _
          rw [ite_eq_left hc]
          simp [nfaPlaceholder, NFA.start]; rfl)
      exact ((@path_iff_of_epsilon optional _ _ _ _) head_lt head_ge eq tail_ge next_lt).mp path
    · apply path.castHead head_lt (show optional.nfaPlaceholder.start < optional.nfa'.size by grind) _ tail_ge
      calc
        _ = @entry optional := optional.get_start
        _ = @split optional := by
          change (if pd.e'.mustConsume then .epsilon pd.nfa.size else @split optional) = _
          exact ite_eq_right hc
        _ = _ := optional.get_placeholder_start.symm
  have transport {i j} {pos pos' : Pos s} {update}
    (path : optional.nfa'.Path optional.nfa.size i pos j pos' update)
    (hi : i < optional.nfaExpr.size) : pd.nfa'.Path pd.nfa.size i pos j pos' update := by
    have nodes {i : Nat} (hi : i < optional.nfaExpr.size) (hs : i < optional.nfa'.size) :
        ∃ ht : i < pd.nfa'.size, optional.nfa'[i] = pd.nfa'[i] := by
      have hi' : i < pd.nfaExpr.size := hi
      have ht : i < pd.nfa'.size := Nat.lt_trans hi' (pd.size_eq_nfaExpr_plus_one ▸ Nat.lt_succ_self _)
      refine ⟨ht, ?_⟩
      rw [optional.get i hs, pd.get i ht]
      rw [dite_eq_left hi, dite_eq_left hi']
      simp [split, nfaExpr, nfaPlaceholder, optional]; rfl
    induction path with
    | last step =>
      obtain ⟨_, eq⟩ := nodes hi step.lt
      exact .last (step.cast eq)
    | more step _ ih =>
      obtain ⟨_, eq⟩ := nodes hi step.lt
      exact .more (step.cast eq) (ih (@step_lt_nfaExpr optional _ _ _ wf next_lt _ _ _ hi step))
  exact transport path (by grind)

end Star

end Compile.ProofData

end Regex.NFA

end