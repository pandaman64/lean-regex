-- TODO: rename to Path.lean
module

public import RegexCorrectness.NFA.Semantics.Path
import RegexCorrectness.NFA.Compile
import RegexCorrectness.NFA.Semantics.ProofData.Compile
import RegexCorrectness.NFA.Semantics.ProofData.Cast

open String (Pos)

public section

namespace Regex.NFA.Compile.ProofData

namespace Empty

variable [Empty] {s : String} {lb} {p p' : Pos s} {j update}

theorem not_step_start : ¬nfa'.Step lb nfa'.start p j p' update := by
  have : nfa'[nfa'.start]'(by simp [size_eq, start_eq]) = .fail := by
    grind only [= get, = start_eq]
  grind only [= start_eq, = size_eq, = Step.iff_fail]

theorem not_path_start : ¬nfa'.Path lb nfa'.start p j p' update := by
  intro path
  cases path with
  | last step => exact not_step_start step
  | more step => exact not_step_start step

end Empty

namespace Epsilon

variable [Epsilon] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  j = next ∧ p' = p ∧ update = .none := by
  have : nfa'[nfa'.start]'(by grind only [= size_eq, = start_eq]) = .epsilon next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro step
    cases step <;> simp_all
  . intro ⟨hj, hp, hupdate⟩
    grind => instantiate only [= start_eq, = size_eq, Step.epsilon]

theorem path_start_iff (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p j p' update ↔
  j = next ∧ p' = p ∧ update = [] := by
  apply Iff.intro
  . intro path
    cases path with
    | last step =>
      obtain ⟨rfl, rfl, rfl⟩ := step_start_iff.mp step
      simp
    | more step rest =>
      obtain ⟨rfl, rfl, rfl⟩ := step_start_iff.mp step
      grind only [→ Path.ge]
  . intro ⟨eqj, eqp, equ⟩
    simpa only [eqj, eqp, equ] using .last (step_start_iff.mpr ⟨rfl, rfl, rfl⟩)

end Epsilon

namespace Anchor

variable [Anchor] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  j = next ∧ p' = p ∧ update = .none ∧ anchor.test p := by
  have lt : nfa'.start < nfa'.size := by
    simp [size_eq, start_eq]
  have : nfa'[nfa'.start] = .anchor anchor next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro step
    cases step <;> simp_all
  . intro ⟨hj, hp, hupdate, hcond⟩
    simp_all
    exact .anchor (by simp [start_eq]) lt this hcond

theorem path_start_iff (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p j p' update ↔
  j = next ∧ p' = p ∧ update = [] ∧ anchor.test p := by
  apply Iff.intro
  . intro path
    cases path with
    | last step =>
      simp [step_start_iff] at step
      simp [step]
    | more step rest =>
      simp [step_start_iff] at step
      simp [step] at rest
      have ge := rest.ge
      omega
  . intro ⟨hj, hp, hupdate, hcond⟩
    simp_all
    exact .last (step_start_iff.mpr ⟨rfl, rfl, rfl, hcond⟩)

end Anchor

namespace Char

variable [Char] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  j = next ∧ update = .none ∧ ∃ ne, p' = p.next ne ∧ p.get ne = c := by
  have lt : nfa'.start < nfa'.size := by
    simp [size_eq, start_eq]
  have : nfa'[nfa'.start] = .char c next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro step
    grind
  . intro ⟨hj, hupdate, ne, hp, hget⟩
    simp_all
    exact .char (by simp [start_eq]) lt this ne hget

theorem path_start_iff (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p j p' update ↔
  j = next ∧ update = [] ∧ ∃ ne, p' = p.next ne ∧ p.get ne = c := by
  have lt : nfa'.start < nfa'.size := by
    simp [size_eq, start_eq]
  have : nfa'[nfa'.start] = .char c next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro path
    cases path with
    | last step =>
      simp [step_start_iff] at step
      simp [step]
    | more step rest =>
      simp [step_start_iff] at step
      simp [step] at rest
      have ge := rest.ge
      grind
  . intro ⟨hj, hupdate, ne, hp, hget⟩
    simp [hj, hupdate]
    exact .last (step_start_iff.mpr ⟨rfl, rfl, ne, hp, hget⟩)

end Char

namespace Classes

variable [Classes] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  j = next ∧ update = .none ∧ ∃ ne, p' = p.next ne ∧ p.get ne ∈ cs := by
  have lt : nfa'.start < nfa'.size := by
    simp [size_eq, start_eq]
  have : nfa'[nfa'.start] = .sparse cs next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro step
    grind
  . intro ⟨hj, hupdate, ne, hp, mem⟩
    simp_all
    exact .sparse (by simp [start_eq]) lt this ne mem

theorem path_start_iff (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p j p' update ↔
  j = next ∧ update = [] ∧ ∃ ne, p' = p.next ne ∧ p.get ne ∈ cs := by
  have lt : nfa'.start < nfa'.size := by
    simp [size_eq, start_eq]
  have : nfa'[nfa'.start] = .sparse cs next := by
    simp [start_eq, get_eq]
  apply Iff.intro
  . intro path
    cases path with
    | last step =>
      simp [step_start_iff] at step
      simp [step]
    | more step rest =>
      simp [step_start_iff] at step
      simp [step] at rest
      have ge := rest.ge
      grind
  . intro ⟨hj, hupdate, ne, hp, mem⟩
    simp [hj, hupdate]
    exact .last (step_start_iff.mpr ⟨rfl, rfl, ne, hp, mem⟩)

end Classes

namespace Group

variable [Group] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  j = nfaExpr.start ∧ p' = p ∧ update = .some (2 * tag, p) := by
  grind

theorem step_close_iff :
  nfa'.Step nfa.size nfaClose.start p j p' update ↔
  j = next ∧ p' = p ∧ update = .some (2 * tag + 1, p) := by
  grind

theorem path_start_iff (wf : nfa.WellFormed) (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p next p' update ↔
  ∃ updates,
    update = (2 * tag, p) :: updates ++ [(2 * tag + 1, p')] ∧
    nfaExpr.Path nfaClose.size nfaExpr.start p nfaClose.start p' updates := by
  refine ⟨?_, ?_⟩
  . intro path
    cases path with
    | last step =>
      obtain ⟨h, rfl, rfl⟩ := step_start_iff.mp step
      grind only [= start, = nfaExpr, → Step.ge, = start_eq, = nfaClose, !pushRegex_size_lt, = pushNode_size]
    | more step rest =>
      obtain ⟨rfl, rfl, rfl⟩ := step_start_iff.mp step
      have rest := castToExpr wf next_lt rest
      obtain ⟨p', updates, updates', rfl, path, path'⟩ :=
        rest.path_next_of_ne (show nfaClose.pushRegex nfaClose.start e' = nfaExpr by grind) (by grind) (by grind) (by grind)
      cases path' with
      | last step' =>
        obtain ⟨_, rfl, rfl⟩ := step_close_iff.mp (step'.cast (lt := by grind) (by grind))
        exact ⟨updates, by simp, path⟩
      | more step' rest' =>
        obtain ⟨h, rfl, rfl⟩ := step_close_iff.mp (step'.cast (lt := by grind) (by grind))
        grind only [→ Path.ge]
  . intro ⟨updates, hupdate, path⟩
    have path : nfa'.Path nfa.size nfaExpr.start p nfaClose.start p' updates :=
      (castFromExpr path).liftBound (by grind)
    have path : nfa'.Path nfa.size nfa'.start p nfaClose.start p' ((2 * tag, p) :: updates) :=
      .more (step_start_iff.mpr ⟨rfl, rfl, rfl⟩) path
    have path : nfa'.Path nfa.size nfa'.start p next p' ((2 * tag, p) :: updates ++ [(2 * tag + 1, p')]) :=
      path.trans (.last (step_close_iff.mpr ⟨rfl, rfl, rfl⟩))
    simpa [hupdate] using path

end Group

namespace Alternate

variable [Alternate] {s : String} {lb} {p p' : Pos s} {j update}

theorem step_start_iff :
  nfa'.Step nfa.size nfa'.start p j p' update ↔
  (j = nfa₁.start ∨ j = nfa₂.start) ∧ p' = p ∧ update = .none := by
  grind

theorem path_start_iff (wf : nfa.WellFormed) (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p next p' update ↔
  nfa₁.Path nfa.size nfa₁.start p next p' update ∨ nfa₂.Path nfa₁.size nfa₂.start p next p' update := by
  refine ⟨?_, fun h => h.elim ?_ ?_⟩
  . intro path
    cases path with
    | last step =>
      obtain ⟨h, rfl, rfl⟩ := step_start_iff.mp step
      grind
    | @more _ _ i p₁ _ _ update updates step path =>
      obtain ⟨h, rfl, rfl⟩ := step_start_iff.mp step
      cases h with
      | inl h =>
        subst h
        exact .inl (castTo₁ wf next_lt path)
      | inr h =>
        subst h
        have path₂ : nfa₂.Path nfa.size nfa₂.start p₁ next p' updates := castTo₂ wf next_lt path
        have path₂ : nfa₂.Path nfa₁.size nfa₂.start p₁ next p' updates := by
          apply path₂.liftBound' (by grind)
          intro p p' i j update ge₁ ge step
          cases (step.liftBound' ge₁).eq_or_ge_of_pushRegex with
          | inl eq =>
            have : nfa.size ≤ next := eq ▸ ge
            grind
          | inr ge => exact ge
        exact .inr path₂
  . intro path₁
    have path₁ := castFrom₁ path₁
    exact .more (step_start_iff.mpr ⟨.inl rfl, rfl, rfl⟩) path₁
  . intro path₂
    have path₂ := castFrom₂ (path₂.liftBound (by grind))
    exact .more (step_start_iff.mpr ⟨.inr rfl, rfl, rfl⟩) path₂

end Alternate

namespace Concat

variable [Concat] {s : String} {lb} {p p' : Pos s} {j update}

theorem path_start_iff (wf : nfa.WellFormed) (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p next p' update ↔
  ∃ pm updates₁ updates₂,
    update = updates₁ ++ updates₂ ∧
    nfa'.Path nfa₂.size nfa'.start p nfa₂.start pm updates₁ ∧
    nfa₂.Path nfa.size nfa₂.start pm next p' updates₂ := by
  refine ⟨?_, ?_⟩
  . intro path
    obtain ⟨pm, updates₁, updates₂, rfl, path₁, path₂⟩ :=
      path.path_next_of_ne (show nfa₂.pushRegex nfa₂.start e₁ = nfa' by grind) (by grind) (by grind) (by grind)
    exact ⟨pm, updates₁, updates₂, rfl, path₁, castTo₂ wf next_lt path₂⟩
  . intro ⟨pm, updates₁, updates₂, hupdate, path₁, path₂⟩
    simpa [hupdate] using (path₁.liftBound (by grind)).trans (castFrom₂ path₂)

end Concat

namespace Star

variable [Star] {s : String} {lb} {p p' : Pos s} {j update}

private theorem step_iff_of_split {i : Nat} {lt : i < nfa'.size}
    (eq : nfa'[i] = split) (ge : nfa.size ≤ i) :
    nfa'.Step nfa.size i p j p' update ↔
      (j = nfaExpr.start ∨ j = next) ∧ p' = p ∧ update = .none := by
  cases hg : greedy
  · have eq' : nfa'[i] = .split next nfaExpr.start := by simpa [split, hg] using eq
    simp [Step.iff_split eq', ge, or_comm]
  · have eq' : nfa'[i] = .split nfaExpr.start next := by simpa [split, hg] using eq
    simp [Step.iff_split eq', ge]

private theorem path_iff_of_split {i : Nat} {lt : i < nfa'.size} (eq : nfa'[i] = split)
    (ge : nfa.size ≤ i) (next_lt : next < nfa.size) :
    nfa'.Path nfa.size i p next p' update ↔
      (p' = p ∧ update = []) ∨ nfa'.Path nfa.size nfaExpr.start p next p' update := by
  have body_ge : nfa.size ≤ nfaExpr.start := by grind
  refine ⟨?_, fun h => h.elim ?_ ?_⟩
  · intro path
    cases path with
    | last step =>
      obtain ⟨_, rfl, rfl⟩ := (step_iff_of_split eq ge).mp step
      exact .inl ⟨rfl, rfl⟩
    | more step path =>
      obtain ⟨h, rfl, rfl⟩ := (step_iff_of_split eq ge).mp step
      cases h with
      | inl h => exact .inr (h ▸ path)
      | inr h => exact False.elim (Nat.not_le_of_lt (h.symm ▸ next_lt) path.ge)
  · intro ⟨hp, hupdate⟩
    subst p' update
    exact .last ((step_iff_of_split eq ge).mpr ⟨.inr rfl, rfl, rfl⟩)
  · intro path
    exact .more ((step_iff_of_split eq ge).mpr ⟨.inl rfl, rfl, rfl⟩) path

theorem path_start_iff (next_lt : next < nfa.size) :
  nfa'.Path nfa.size nfa'.start p next p' update ↔
  (required = false ∧ p' = p ∧ update = []) ∨ nfa'.Path nfa.size nfaExpr.start p next p' update := by
  have start_lt : nfa'.start < nfa'.size := by grind
  have start_ge : nfa.size ≤ nfa'.start := by grind
  cases hr : required
  · by_cases hc : e'.mustConsume
    · have eq : nfa'[nfa'.start] = .epsilon nfaPlaceholder.start := by
        simpa [entry, hr, hc, nfaPlaceholder, NFA.start] using get_start
      have backedge_ge : nfa.size ≤ nfaPlaceholder.start := by grind
      rw [path_iff_of_epsilon start_lt start_ge eq backedge_ge next_lt]
      simpa using path_iff_of_split get_placeholder_start backedge_ge next_lt
    · have eq : nfa'[nfa'.start] = split := by simpa [entry, hr, hc] using get_start
      simpa using path_iff_of_split eq start_ge next_lt
  · have eq : nfa'[nfa'.start] = .epsilon nfaExpr.start := by simpa [entry, hr] using get_start
    simpa using path_iff_of_epsilon start_lt start_ge eq (show nfa.size ≤ nfaExpr.start by grind) next_lt

end Star

end Regex.NFA.Compile.ProofData

end