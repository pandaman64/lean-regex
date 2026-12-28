module

import all Regex.NFA
import all Regex.NFA.Compile.Basic
public import Regex.NFA.Compile
public import RegexCorrectness.NFA.Basic
public import RegexCorrectness.Data.Expr.Semantics.Separation

import Mathlib.Tactic.Common

open Regex.Data (Expr)

public section

namespace Regex.NFA

@[grind =>]
theorem ge_pushRegex_start {nfa next e result} (eq : pushRegex nfa next e = result) :
  nfa.size ≤ result.start := by
  show nfa.size ≤ result.size - 1
  grind

open Compile.ProofData in
theorem eq_or_ge_of_step_pushRegex {nfa next e result} {i j : Nat} (eq : pushRegex nfa next e = result)
  (h₁ : nfa.size ≤ i) (h₂ : i < result.size)
  (step : (∃ c, j ∈ result[i].charStep c) ∨ j ∈ result[i].εStep) :
  j = next ∨ nfa.size ≤ j := by
  induction e generalizing nfa next result with
  | empty =>
    let pd := Empty.intro eq
    simp [pd.eq_result eq, pd.size_eq] at step h₂
    have : i = pd.nfa.size := Nat.eq_of_le_of_lt_succ h₁ h₂
    simp [this, Node.charStep, Node.εStep, pd.get_eq] at step
  | epsilon | char c =>
    try let pd := Epsilon.intro eq
    try let pd := Char.intro eq
    simp [pd.eq_result eq, pd.size_eq] at step h₂
    have : i = pd.nfa.size := Nat.eq_of_le_of_lt_succ h₁ h₂
    simp [this, Node.charStep, Node.εStep, pd.get_eq] at step
    exact .inl step
  | anchor a =>
    let pd := Anchor.intro eq
    simp [pd.eq_result eq, pd.size_eq] at step h₂
    have : i = pd.nfa.size := Nat.eq_of_le_of_lt_succ h₁ h₂
    simp [this, Node.charStep, Node.εStep, pd.get_eq] at step
  | classes cs =>
    let pd := Classes.intro eq
    simp [pd.eq_result eq, pd.size_eq] at step h₂
    have : i = pd.nfa.size := Nat.eq_of_le_of_lt_succ h₁ h₂
    simp [this, Node.charStep, Node.εStep, pd.get_eq] at step
    exact .inl step.2
  | group _ e ih =>
    let pd := Group.intro eq
    simp [pd.eq_result eq] at step h₂

    have nlt : ¬i < pd.nfa.size := Nat.not_lt_of_ge h₁
    have get := pd.get i h₂
    simp [nlt] at get
    split_ifs at get
    next =>
      simp [get, Node.charStep, Node.εStep] at step
      exact .inl step
    next h₁ h₂ =>
      have : j = Group.nfaClose.start ∨ Group.nfaClose.size ≤ j := by
        have : ¬i = nfa.size := h₁
        have : nfa.size < i := by omega
        have h₁ : Group.nfaClose.size ≤ i := by
          simp [Group.nfaClose]
          exact this
        exact ih rfl h₁ h₂ (get ▸ step)
      simp [Group.nfaClose] at this
      cases this with
      | inl eq => exact .inr (Nat.le_of_eq eq.symm)
      | inr le => exact .inr (Nat.le_of_lt le)
    next =>
      simp [get, Node.charStep, Node.εStep] at step
      simp [step]
      exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfaClose_property) (ge_pushRegex_start rfl))
  | alternate e₁ e₂ ih₁ ih₂ =>
    let pd := Alternate.intro eq
    simp [pd.eq_result eq] at step h₂

    have nlt : ¬i < pd.nfa.size := Nat.not_lt_of_ge h₁
    have get := pd.get i h₂
    simp [nlt] at get
    split_ifs at get
    next h₂ => exact ih₁ rfl h₁ h₂ (get ▸ step)
    next h₁ h₂ =>
      have := ih₂ rfl (Nat.le_of_not_lt h₁) h₂ (get ▸ step)
      cases this with
      | inl eq => exact .inl eq
      | inr le => exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfa₁_property) le)
    next =>
      simp [get, Node.charStep, Node.εStep] at step
      cases step with
      | inl eq₁ => exact .inr (eq₁ ▸ (ge_pushRegex_start (result := pd.nfa₁) rfl))
      | inr eq₂ =>
        have := ge_pushRegex_start (result := pd.nfa₂) rfl
        exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfa₁_property) (eq₂ ▸ this))
  | concat e₁ e₂ ih₁ ih₂ =>
    let pd := Concat.intro eq
    simp [pd.eq_result eq] at step h₂

    have nlt : ¬i < pd.nfa.size := Nat.not_lt_of_ge h₁
    have get := pd.get i h₂
    split_ifs at get
    next h₂ => exact ih₂ rfl h₁ h₂ (get ▸ step)
    next h₁ =>
      have := ih₁ (pd.eq_push).symm (Nat.le_of_not_lt h₁) h₂ step
      cases this with
      | inl eq => exact .inr (eq ▸ ge_pushRegex_start rfl)
      | inr le => exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfa₂_property) le)
  | loop required greedy e ih =>
    let pd := Star.intro eq
    simp [pd.eq_result eq] at step h₂

    have of_get_eq_split (get : pd.nfa'[i] = pd.split) : j = next ∨ nfa.size ≤ j := by
      unfold Star.split at get
      split at get
      next =>
        simp [get, Node.charStep, Node.εStep] at step
        cases step with
        | inl eq => exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfaPlaceholder_property) (eq ▸ ge_pushRegex_start rfl))
        | inr eq => exact .inl eq
      next =>
        simp [get, Node.charStep, Node.εStep] at step
        cases step with
        | inl eq => exact .inl eq
        | inr eq => exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfaPlaceholder_property) (eq ▸ ge_pushRegex_start rfl))

    have nlt : ¬i < pd.nfa.size := Nat.not_lt_of_ge h₁
    have get := pd.get i h₂
    simp [nlt] at get
    split_ifs at get
    next => exact of_get_eq_split get
    next h₁' =>
      cases ih rfl (by grind) h₁' (get ▸ step) with
      | inl eq => exact .inr (Nat.le_of_eq eq.symm)
      | inr le => exact .inr (Nat.le_trans (Nat.le_of_lt pd.nfaPlaceholder_property) le)
    next =>
      by_cases hr : pd.required = true
      · have entry := get.trans (show pd.entry = .epsilon pd.nfaExpr.start by simp [Star.entry, hr])
        have st := step
        simp [entry, Node.charStep, Node.εStep] at st
        exact .inr (st ▸ Nat.le_trans (Nat.le_of_lt pd.nfaPlaceholder_property) (ge_pushRegex_start rfl))
      · by_cases hc : pd.e'.mustConsume
        · have entry := get.trans (show pd.entry = .epsilon pd.nfa.size by simp [Star.entry, hr, hc])
          have st := step
          simp [entry, Node.charStep, Node.εStep] at st
          exact .inr (st ▸ Nat.le_refl _)
        · exact of_get_eq_split (get.trans (by simp [Star.entry, hr, hc]))

theorem mem_save_of_mem_tags_pushRegex {nfa : NFA} {next e tag} (h : tag ∈ e.tags) :
  ∃ (i : Fin (nfa.pushRegex next e).size) (offset : Nat), (nfa.pushRegex next e)[i] = .save (2 * tag + 1) offset := by
  fun_induction pushRegex nfa next e
  next => grind [Expr.tags]
  next => grind [Expr.tags]
  next => grind [Expr.tags]
  next => grind [Expr.tags]
  next => grind [Expr.tags]
  next nfa next tag' e nfaClose nfaExpr ih =>
    simp only [Expr.tags, Finset.mem_union, Finset.mem_singleton] at h
    cases h with
    | inl eq => exact ⟨⟨nfa.size, by grind⟩, next, by grind⟩
    | inr h =>
      obtain ⟨i, offset, eq⟩ := ih h
      exact ⟨⟨i, by grind⟩, offset, by grind⟩
  next nfa next e₁ e₂ nfa₁ start₁ nfa₂ start₂ split ih₁ ih₂ =>
    simp only [Expr.tags, Finset.mem_union] at h
    cases h with
    | inl h =>
      obtain ⟨i, offset, eq⟩ := ih₁ h
      exact ⟨⟨i, by grind⟩, offset, by grind⟩
    | inr h =>
      obtain ⟨i, offset, eq⟩ := ih₂ h
      exact ⟨⟨i, by grind⟩, offset, by grind⟩
  next nfa next e₁ e₂ nfa₂ ih₂ ih₁ =>
    simp only [Expr.tags, Finset.mem_union] at h
    cases h with
    | inl h =>
      obtain ⟨i, offset, eq⟩ := ih₁ h
      exact ⟨⟨i, by grind⟩, offset, by grind⟩
    | inr h =>
      obtain ⟨i, offset, eq⟩ := ih₂ h
      exact ⟨⟨i, by grind⟩, offset, by grind⟩
  next nfa next required greedy e patchAt placeholder compiled split quest patched ih =>
    simp only [Expr.tags] at h
    obtain ⟨i, offset, eq⟩ := ih h

    let pd := Compile.ProofData.Star.intro' nfa next required greedy e
    show ∃ (i : Fin pd.nfa'.size) (offset : Nat), pd.nfa'[i] = .save (2 * tag + 1) offset
    have lt' : i < pd.nfa'.size := Nat.lt_trans i.isLt (show pd.nfaExpr.size < pd.nfa'.size by grind)
    have eq' : pd.nfa'[i] = compiled[i] := by
      have get := pd.get i lt'
      split_ifs at get
      next h =>
        have eq' : compiled[i.val] = nfa[i.val] := by
          unfold compiled placeholder
          rw [pushRegex_get_lt i (Nat.lt_trans h (show nfa.size < _ by grind))]
          exact pushNode_get_lt i (show i < nfa.size from h)
        exact get.trans eq'.symm
      next h =>
        have eq' : (placeholder.pushRegex patchAt e)[i.val] = .fail := by
          have lt : i < (nfa.pushNode .fail).size := by
            show i < (pd.nfa.pushNode .fail).size
            grind only [= pushNode_size]
          unfold placeholder
          rw! [pushRegex_get_lt i lt, h]
          exact pushNode_get_eq
        simp [eq'] at eq
      next h => exact get
      next h => exact (h i.isLt).elim
    exact ⟨⟨i, lt'⟩, offset, eq' ▸ eq⟩

theorem mem_save_of_mem_tags_compile {e tag} (h : tag ∈ e.tags) :
  ∃ (i : Fin (compile e).size) (offset : Nat), (compile e)[i] = .save (2 * tag + 1) offset :=
  mem_save_of_mem_tags_pushRegex h

theorem lt_of_mem_tags_compile {e tag} (h : tag ∈ e.tags) :
  2 * tag < (compile e).maxTag := by
  have ⟨i, offset, eq⟩ := mem_save_of_mem_tags_compile h
  exact (compile e).le_maxTag i eq

theorem ne_done_of_pushRegex_ge {nfa next e} (i : Nat)
  (h₁ : nfa.size ≤ i) (h₂ : i < (pushRegex nfa next e).size) :
  (pushRegex nfa next e)[i] ≠ .done := by
  fun_induction pushRegex nfa next e
  case case9 nfa next required greedy e patchAt placeholder compiled split quest patched ih =>
    let pd := Compile.ProofData.Star.intro' nfa next required greedy e
    show pd.nfa'[i] ≠ .done
    let get := pd.get i h₂
    split_ifs at get
    next h => exact (Nat.not_le_of_lt h h₁).elim
    next => grind only [= Compile.ProofData.Star.split]
    next h =>
      refine get ▸ ih ?_ h
      unfold placeholder
      rw [pushNode_size]
      show pd.nfa.size + 1 ≤ i
      grind
    next => grind only [= Compile.ProofData.Star.entry, = Compile.ProofData.Star.split]
  all_goals grind

@[grind =]
theorem done_iff_zero_compile {e} (i : Nat) (h : i < (compile e).size) :
  (compile e)[i] = .done ↔ i = 0 := by
  apply Iff.intro
  . intro eq
    if h' : i = 0 then
      exact h'
    else
      exact (ne_done_of_pushRegex_ge i (by grind [NFA.done]) h eq).elim
  . intro eq
    unfold compile
    rw! [eq, pushRegex_get_lt 0 (by grind [NFA.done])]
    grind [NFA.done]

theorem lt_zero_size_compile {e} : 0 < (compile e).size := by
  grind [compile]

theorem lt_zero_start_compile {e} : 0 < (compile e).start := by
  show 0 < (pushRegex NFA.done 0 e).start
  grind [NFA.done]

end Regex.NFA

end