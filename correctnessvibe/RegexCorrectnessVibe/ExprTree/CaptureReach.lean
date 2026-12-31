module

public import RegexCorrectness.Data.Expr.Semantics.Captures
public import RegexCorrectnessVibe.Backtracking.Basic
import RegexCorrectnessVibe.ExprTree.Correctness
import RegexCorrectnessVibe.ExprTree.Endpoint

public section

namespace Regex.NFA.Semantics.Backtracking

open Regex.Data (Expr CaptureGroups)

/-- Transfer syntactic endpoint completeness to the compiled backtracking tree. -/
theorem captures_explore_has_endpoint {s : String} {e : Expr} {p q : s.Pos}
    {c : CaptureGroups s} (h : e.Captures p q c) :
    ∃ slots, (q, slots) ∈ (tree e p).leaves := by
  obtain ⟨writes, hit⟩ := Expr.Ordered.mem_tree_leaves_if_captures h
  refine ⟨historySlots writes, ?_⟩
  rw [← Expr.Ordered.leaves_compile_eq]
  exact List.mem_map_of_mem hit

end Regex.NFA.Semantics.Backtracking

end
