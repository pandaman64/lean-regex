module

public import RegexCorrectnessVibe.ExprTree.Captures
public import RegexCorrectnessVibe.ExprTree.Correctness
import RegexCorrectnessVibe.ExprTree.CaptureReach

open Regex.NFA.Semantics.Backtracking

public section
namespace Regex.Data.Expr.Ordered

/-- Capture derivations and the ordered tree agree on reachable endpoints.
The ordered tree need not retain the captures of every derivation. -/
theorem exists_leaf_iff_captures {s : String} {e : Expr} {p q : s.Pos} :
    (∃ writes, (q, writes) ∈ (tree e p).leaves) ↔ ∃ groups, Expr.Captures p q groups e := by
  constructor
  · rintro ⟨writes, hit⟩
    obtain ⟨groups, cap, _⟩ := captures_of_mem_leaves hit
    exact ⟨groups, cap⟩
  · rintro ⟨groups, cap⟩
    obtain ⟨slots, hit⟩ := captures_explore_has_endpoint cap
    rw [← leaves_compile_eq] at hit
    obtain ⟨⟨stop, writes⟩, mem, eq⟩ := List.mem_map.mp hit
    have eStop : stop = q := congrArg Prod.fst eq
    exact ⟨writes, eStop ▸ mem⟩

end Regex.Data.Expr.Ordered
