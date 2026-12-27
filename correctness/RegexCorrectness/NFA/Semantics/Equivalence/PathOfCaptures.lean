module

public import RegexCorrectness.NFA.Semantics.Equivalence.Basic
public import RegexCorrectness.NFA.Semantics.Path
import RegexCorrectness.NFA.Semantics.ProofData
import all Regex.NFA.Compile.Basic

namespace Regex.NFA

open Regex.Data (Expr CaptureGroups)
open String (Pos)

variable {s : String} {nfa : NFA} {next e result} {pos pos' : Pos s} {groups : CaptureGroups s}

theorem path_of_captures.group {tag} (eq : nfa.pushRegex next (.group tag e) = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (ih : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update) :
  ∃ update, EquivUpdate (.group tag pos pos' groups) update ∧ result.Path nfa.size result.start pos next pos' update := by
  open Compile.ProofData Group in
  let pd := Group.intro eq
  simp only [eq_result eq]

  have wfClose := wfClose wf next_lt
  have ⟨updates, eqv, path⟩ := ih (show nfaClose.pushRegex nfaClose.start e' = nfaExpr from rfl) wfClose wfClose.start_lt
  exact ⟨
    (2 * tag, pos) :: updates ++ [(2 * tag + 1, pos')],
    .group eqv,
    (pd.path_start_iff wf next_lt).mpr ⟨updates, by simp; rfl, path⟩
  ⟩

theorem path_of_captures.alternateLeft {e₁ e₂} (eq : nfa.pushRegex next (.alternate e₁ e₂) = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (ih : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e₁ = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update) :
  ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update := by
  open Compile.ProofData Alternate in
  let pd := Alternate.intro eq
  simp only [eq_result eq]

  have ⟨update, eqv, path⟩ := ih (show nfa.pushRegex next e₁ = nfa₁ from rfl) wf next_lt
  exact ⟨update, eqv, (pd.path_start_iff wf next_lt).mpr (.inl path)⟩

theorem path_of_captures.alternateRight {e₁ e₂} (eq : nfa.pushRegex next (.alternate e₁ e₂) = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (ih : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e₂ = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update) :
  ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update := by
  open Compile.ProofData Alternate in
  let pd := Alternate.intro eq
  simp only [eq_result eq]

  have wf₁ := wf₁ wf next_lt
  have ⟨update, eqv, path⟩ := ih (show nfa₁.pushRegex next e₂ = nfa₂ from rfl) wf₁ (Nat.lt_trans next_lt nfa₁_property)
  exact ⟨update, eqv, (pd.path_start_iff wf next_lt).mpr (.inr path)⟩

theorem path_of_captures.concat {pos'' e₁ e₂ groups₁ groups₂} (eq : nfa.pushRegex next (.concat e₁ e₂) = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (ih₁ : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e₁ = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups₁ update ∧ result.Path nfa.size result.start pos next pos' update)
  (ih₂ : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e₂ = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups₂ update ∧ result.Path nfa.size result.start pos' next pos'' update) :
  ∃ update, EquivUpdate (.concat groups₁ groups₂) update ∧ result.Path nfa.size result.start pos next pos'' update := by
  open Compile.ProofData Concat in
  let pd := Concat.intro eq
  simp only [pd.eq_result eq]

  have wf₂ := wf₂ wf next_lt
  have ⟨update₁, eqv₁, path₁⟩ := ih₁ eq_push.symm wf₂ wf₂.start_lt
  have ⟨update₂, eqv₂, path₂⟩ := ih₂ (show nfa.pushRegex next e₂ = nfa₂ from rfl) wf next_lt
  exact ⟨
    update₁ ++ update₂,
    .concat eqv₁ eqv₂,
    (pd.path_start_iff wf next_lt).mpr ⟨pos', update₁, update₂, rfl, path₁, path₂⟩
  ⟩

theorem path_of_captures.loopConcat {pos'' required greedy e groups₁ groups₂} (eq : nfa.pushRegex next (.loop required greedy e) = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (ih₁ : ∀ {nfa : NFA} {next result}, nfa.pushRegex next e = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups₁ update ∧ result.Path nfa.size result.start pos next pos' update)
  (ih₂ : ∀ {nfa : NFA} {next result}, nfa.pushRegex next (.loop false greedy e) = result →
    nfa.WellFormed →
    next < nfa.size →
    ∃ update, EquivUpdate groups₂ update ∧ result.Path nfa.size result.start pos' next pos'' update) :
  ∃ update, EquivUpdate (.concat groups₁ groups₂) update ∧ result.Path nfa.size result.start pos next pos'' update := by
  open Compile.ProofData Star in
  let pd := Star.intro eq
  simp only [pd.eq_result eq]

  -- Since v4.29.0, many tactics and defeqs cannot reduce `Star.intro`. So we do it here manually.
  have : e = pd.e' := by
    have h : Expr.loop required greedy e = Expr.loop pd.required pd.greedy pd.e' := pd.expr_eq
    injection h
  have wfPlaceholder := wfPlaceholder wf
  have ⟨updates₁, eqv₁, path₁⟩ :=
    ih₁ (show nfaPlaceholder.pushRegex nfaPlaceholder.start e = nfaExpr by grind) wfPlaceholder wfPlaceholder.start_lt
  have ⟨updates₂, eqv₂, path₂⟩ := ih₂ (result := nfa.pushRegex next (.loop false greedy e)) rfl wf next_lt
  exists updates₁ ++ updates₂, .concat eqv₁ eqv₂
  apply (pd.path_start_iff next_lt).mpr (.inr ?_)

  have path₁ : nfa'.Path nfa.size nfaExpr.start pos nfaPlaceholder.start pos' updates₁ :=
    (castFromExpr path₁).liftBound (show pd.nfa.size ≤ pd.nfaPlaceholder.size by grind)
  have path₂ := pd.castOptionalTail wf next_lt (by
    have hg : greedy = pd.greedy := rfl
    rw [← hg, ← ‹e = pd.e'›]
    exact path₂)
  exact path₁.trans path₂

public theorem path_of_captures (eq : nfa.pushRegex next e = result)
  (wf : nfa.WellFormed) (next_lt : next < nfa.size)
  (c : e.Captures pos pos' groups) :
  ∃ update, EquivUpdate groups update ∧ result.Path nfa.size result.start pos next pos' update := by
  open Compile.ProofData in
  induction c generalizing nfa next result with
  | char ne hc =>
    let pd := Char.intro eq
    exists [], .empty
    simp only [pd.eq_result eq]
    apply (pd.path_start_iff next_lt).mpr
    exact ⟨rfl, rfl, ne, rfl, hc⟩
  | sparse ne mem =>
    let pd := Classes.intro eq
    exists [], .empty
    simp only [pd.eq_result eq]
    apply (pd.path_start_iff next_lt).mpr
    exact ⟨rfl, rfl, ne, rfl, mem⟩
  | epsilon =>
    let pd := Epsilon.intro eq
    exists [], .empty
    simp only [pd.eq_result eq]
    apply (pd.path_start_iff next_lt).mpr
    trivial
  | anchor h =>
    let pd := Anchor.intro eq
    exists [], .empty
    simp only [pd.eq_result eq]
    apply (pd.path_start_iff next_lt).mpr
    trivial
  | group c ih => exact path_of_captures.group eq wf next_lt ih
  | alternateLeft c ih => exact path_of_captures.alternateLeft eq wf next_lt ih
  | alternateRight c ih => exact path_of_captures.alternateRight eq wf next_lt ih
  | concat _ _ ih₁ ih₂ => exact path_of_captures.concat eq wf next_lt ih₁ ih₂
  | @loopEpsilon pos _ _ =>
    let pd := Star.intro eq
    exists [], .empty
    simp only [pd.eq_result eq]
    exact (pd.path_start_iff next_lt).mpr (.inl ⟨rfl, rfl, rfl⟩)
  | loopConcat c₁ _ ih₁ ih₂ => exact path_of_captures.loopConcat eq wf next_lt ih₁ ih₂

public theorem path_of_captures_compile (eq : compile e = nfa) (c : e.Captures pos pos' groups) :
  ∃ update, EquivUpdate groups update ∧ nfa.Path 1 nfa.start pos 0 pos' update := by
  simp [←eq, compile]
  exact path_of_captures rfl done_WellFormed (by decide) c

end Regex.NFA