module

public import RegexCorrectness.Ordered.ExprTree.Captures
public import RegexCorrectness.Ordered.ExprTree.Endpoint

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
    exact mem_tree_leaves_of_captures cap

end Regex.Data.Expr.Ordered
