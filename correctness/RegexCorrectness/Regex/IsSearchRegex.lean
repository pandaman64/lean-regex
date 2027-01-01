module

import all Regex.Syntax.Ast
import all Regex.Syntax.Parser.Basic
import all Regex.Regex.Basic
public import Regex.Regex
public import RegexCorrectness.Data.Expr.Semantics.Separation
import RegexCorrectness.NFA.Compile
import RegexCorrectness.Syntax.Ast

open Regex.Data (Expr)

public section

namespace Regex

@[expose]
def IsSearchRegex (re : Regex) : Prop :=
  ∃ e : Expr,
    re.nfa = NFA.compile (.group 0 e) ∧
    Expr.Disjoint (.group 0 e) ∧
    re.maxTag = re.nfa.maxTag ∧
    re.optimizationInfo = .fromExpr (.group 0 e)

namespace IsSearchRegex

theorem of_fromExpr {e : Expr} (h : Expr.Disjoint (.group 0 e)) : IsSearchRegex (.fromExpr (.group 0 e)) := by
  simp [fromExpr]
  exact ⟨e, rfl, h, rfl, rfl⟩

theorem of_parse {s : String} {re : Regex} (h : Regex.parse s = .ok re) :
  IsSearchRegex re := by
  simp [Regex.parse, Regex.parseAux, Regex.Syntax.Parser.parseAux] at h
  set parseResult := Regex.Syntax.Parser.parseAst s
  match h' : parseResult with
  | .ok ast =>
    simp [Except.map] at h
    have ⟨e, eq⟩ := Regex.Syntax.Parser.Ast.toRegex_group_of_group ast
    have disj : Expr.Disjoint (.group 0 e) :=
      eq ▸ Regex.Syntax.Parser.Ast.toRegex_disjoint (.group ast)
    simp only [Regex.Syntax.Parser.Ast.toRegex] at eq
    -- `simp` orients `h` as `re = fromExpr …` on v4.36.0.
    rw [h, eq]
    exact of_fromExpr disj
  | .error _ => simp [Except.map] at h

noncomputable def inner {re : Regex} (s : IsSearchRegex re) : Expr :=
  s.choose

noncomputable def expr {re : Regex} (s : IsSearchRegex re) : Expr :=
  .group 0 s.inner

theorem nfa_eq {re : Regex} (s : IsSearchRegex re) : re.nfa = NFA.compile s.expr :=
  s.choose_spec.1

theorem disj {re : Regex} (s : IsSearchRegex re) : Expr.Disjoint s.expr :=
  s.choose_spec.2.1

theorem maxTag_eq {re : Regex} (s : IsSearchRegex re) : re.maxTag = re.nfa.maxTag :=
  s.choose_spec.2.2.1

theorem optimizationInfo_eq {re : Regex} (s : IsSearchRegex re) : re.optimizationInfo = .fromExpr s.expr :=
  s.choose_spec.2.2.2

@[grind →]
theorem le_maxTag {re : Regex} (s : IsSearchRegex re) : 1 ≤ re.maxTag := by
  simp [s.maxTag_eq, s.nfa_eq]
  show 2 * 0 < (NFA.compile s.expr).maxTag
  apply NFA.lt_of_mem_tags_compile
  simp [expr, Expr.tags]

@[grind →]
theorem lt_of_mem_tags {re : Regex} {tag : Nat} (s : IsSearchRegex re) (h : tag ∈ s.expr.tags) :
  2 * tag < re.maxTag :=
  s.maxTag_eq ▸ s.nfa_eq ▸ NFA.lt_of_mem_tags_compile h

end IsSearchRegex

end Regex

end
