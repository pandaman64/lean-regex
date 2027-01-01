module

public import RegexCorrectness.Ordered.ExprTree.Captures
public import RegexCorrectness.Ordered.ExprTree.Search
public import RegexCorrectness.Ordered.Search.Prefilter
import RegexCorrectness.Ordered.Compiler.Correctness
import RegexCorrectness.Ordered.Backtracking.Tree

open String (Pos)
open Regex.Data (Expr)
open Regex.NFA.Semantics.Backtracking (Tree)

public section

namespace Regex.IsSearchRegex

open Regex.NFA.Semantics.Backtracking (firstAt firstAtOrAfter)

/-- The prefilter preserves the complete NFA-tree search result. The
success witness comes from the Expr tree, without using `NFA.Path`. -/
theorem tree_firstAtOrAfter_eq_of_findStart {re : Regex} (isr : re.IsSearchRegex)
    {s : String} (p : Pos s) :
    firstAtOrAfter re.nfa.nodes re.nfa.start p =
      firstAtOrAfter re.nfa.nodes re.nfa.start (re.optimizationInfo.findStart p) := by
  apply isr.firstAtOrAfter_eq_of_findStart
  intro a b slots hit
  rw [isr.nfa_eq, ← Expr.Ordered.first_compile_eq] at hit
  cases hf : (Expr.Ordered.tree isr.expr a).first with
  | none => simp [hf] at hit
  | some r =>
    obtain ⟨q, writes⟩ := r
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨groups, cap, _⟩ := Expr.Ordered.captures_of_mem_leaves (Tree.mem_leaves_of_first hf)
    exact ⟨groups, hit.1 ▸ cap⟩

end Regex.IsSearchRegex

end
