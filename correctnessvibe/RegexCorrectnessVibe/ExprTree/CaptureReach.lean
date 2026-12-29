module

public import RegexCorrectness.Data.Expr.Semantics.Captures
public import RegexCorrectnessVibe.Backtracking.Basic
import all Regex.NFA.Compile.Basic
import Regex.NFA.Compile.ProofData.Basic
import all RegexCorrectnessVibe.ExprTree.Reachability

set_option autoImplicit false

public section

namespace Regex.NFA.Semantics.Backtracking

open Regex.Data (Expr CaptureGroups)
open Regex.NFA.Compile (ProofData)

/-- The code of a compiled fragment agrees with the final NFA at each node it adds. -/
private def Agrees (final : NFA) (lo : Nat) (frag : NFA) : Prop :=
  ∀ i, lo ≤ i → ∀ hi : i < frag.size, final.nodes[i]? = some (frag[i]'hi)

private theorem Agrees.node {final frag : NFA} {lo i : Nat} {instr : NFA.Node}
    (h : Agrees final lo frag) (low : lo ≤ i) {high : i < frag.size}
    (eq : frag[i]'high = instr) : final.nodes[i]? = some instr := by
  rw [h i low high, eq]

private theorem Agrees.sub {final frag child : NFA} {lo lo' : Nat}
    (h : Agrees final lo frag) (low : lo ≤ lo') (high : child.size ≤ frag.size)
    (eq : ∀ i, lo' ≤ i → ∀ hi : i < child.size,
      frag[i]'(Nat.lt_of_lt_of_le hi high) = child[i]'hi) : Agrees final lo' child :=
  fun i li hi => h.node (Nat.le_trans low li) (eq i li hi)

/-- An optional suffix can start at the backedge of the original loop, regardless
of whether that loop required its first iteration. -/
private inductive FragmentStart : Expr → Type where
  | entry {e : Expr} : FragmentStart e
  | back (required : Bool) {greedy : Bool} {body : Expr} : FragmentStart (.loop false greedy body)

private def FragmentStart.expr {e : Expr} (start : FragmentStart e) : Expr :=
  match start with
  | .entry => e
  | @FragmentStart.back required greedy body => .loop required greedy body

private def FragmentStart.pc {e : Expr} (start : FragmentStart e) (base : NFA) (next : Nat) : Nat :=
  match start with
  | .entry => (base.pushRegex next e).start
  | .back _ => base.size

private theorem split_edges {s : String} {final : NFA} {pc body next : Nat} {p : s.Pos}
    {greedy : Bool}
    (node : final.nodes[pc]? = some (if greedy then .split body next else .split next body)) :
    Edge final.nodes pc p body p ∧ Edge final.nodes pc p next p := by
  cases greedy
  · exact ⟨.right node, .left node⟩
  · exact ⟨.left node, .right node⟩

set_option linter.concreteInstances false in
private theorem loop_nodes {final : NFA} [ProofData.Star]
    (h : Agrees final ProofData.nfa.size ProofData.nfa') :
    final.nodes[ProofData.nfa'.start]? = some ProofData.Star.entry ∧
    final.nodes[ProofData.nfa.size]? = some ProofData.Star.split := by
  have low := ProofData.Star.nfaPlaceholder_property
  have high := ProofData.Star.nfaExpr_property
  constructor
  · exact h.node (by rw [ProofData.Star.start_eq]; omega) ProofData.Star.get_start
  · have get := ProofData.Star.get_placeholder_start
    have st : ProofData.Star.nfaPlaceholder.start = ProofData.nfa.size := pushNode_start
    rw [← st]
    exact h.node (Nat.le_of_eq st.symm) get

set_option linter.concreteInstances false in
/-- The body's interval starts after the placeholder, so the patch is outside it. -/
private theorem loop_body_agrees {final : NFA} [ProofData.Star]
    (h : Agrees final ProofData.nfa.size ProofData.nfa') :
    Agrees final ProofData.Star.nfaPlaceholder.size ProofData.Star.nfaExpr := by
  have low := ProofData.Star.nfaPlaceholder_property
  have high := ProofData.Star.size_eq_nfaExpr_plus_one
  apply h.sub (Nat.le_of_lt low) (by omega)
  intro i li hi
  rw [ProofData.Star.get]
  simp [show ¬ i < ProofData.nfa.size by omega, show i ≠ ProofData.nfa.size by omega, hi]

set_option linter.concreteInstances false in
private theorem alternate_node {final : NFA} [ProofData.Alternate]
    (h : Agrees final ProofData.nfa.size ProofData.nfa') :
    final.nodes[ProofData.nfa'.start]? =
      some (.split ProofData.Alternate.nfa₁.start ProofData.Alternate.nfa₂.start) := by
  have ls := ProofData.Alternate.nfa₁_property
  have rs := ProofData.Alternate.nfa₂_property
  have fs := ProofData.Alternate.size_lt₂
  rw [show ProofData.nfa'.start = ProofData.Alternate.nfa₂.size by
    rw [ProofData.Alternate.eq_push, pushNode_start]]
  apply h.node (Nat.le_of_lt (Nat.lt_trans ls rs)) (high := fs)
  rw [ProofData.Alternate.get]
  simp [show ¬ ProofData.Alternate.nfa₂.size < ProofData.nfa.size by omega,
    show ¬ ProofData.Alternate.nfa₂.size < ProofData.Alternate.nfa₁.size by omega]

private theorem prepend {s : String} {final : NFA} {r p q : s.Pos} {pc next : Nat}
    (edge : Edge final.nodes pc p next q) (tail : ∃ n, Reaches final.nodes r n next q) :
    ∃ n, Reaches final.nodes r n pc p := by
  obtain ⟨n, reach⟩ := tail
  exact ⟨n + 1, .step edge reach⟩

set_option linter.style.haveILetI false in
/-- Prepend a capture derivation to any finishing execution. The optional-loop
case is generalized to use the backedge in place of a fresh optional fragment. -/
private theorem captures_reaches_from {s : String} {e : Expr} {p q r : s.Pos}
    {c : CaptureGroups s} (cap : e.Captures p q c) (final : NFA) (base : NFA) (next : Nat)
    (start : FragmentStart e)
    (h : Agrees final base.size (base.pushRegex next start.expr))
    (tail : ∃ n, Reaches final.nodes r n next q) :
    ∃ n, Reaches final.nodes r n (start.pc base next) p := by
  induction cap generalizing base next with
  | @char p c hp hc =>
    cases start
    letI := ProofData.Char.intro' base next c
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
    rw [ProofData.Char.start_eq]
    exact prepend (.char hp (h.node (Nat.le_refl _) ProofData.Char.get_eq) hc) tail
  | @sparse p cs hp hc =>
    cases start
    letI := ProofData.Classes.intro' base next cs
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
    rw [ProofData.Classes.start_eq]
    exact prepend (.classes hp (h.node (Nat.le_refl _) ProofData.Classes.get_eq) hc) tail
  | @epsilon p =>
    cases start
    letI := ProofData.Epsilon.intro' base next
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
    rw [ProofData.Epsilon.start_eq]
    exact prepend (.epsilon (h.node (Nat.le_refl _) ProofData.Epsilon.get_eq)) tail
  | @anchor p a pass =>
    cases start
    letI := ProofData.Anchor.intro' base next a
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
    rw [ProofData.Anchor.start_eq]
    exact prepend (.anchor (h.node (Nat.le_refl _) ProofData.Anchor.get_eq) pass) tail
  | @group p q c tag body _ ih =>
    cases start
    letI := ProofData.Group.intro' base next tag body
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
    have csize := ProofData.Group.nfaClose_property
    have bsize := ProofData.Group.nfaExpr_property
    have fsize := ProofData.Group.size_lt_expr'
    have closeNode : final.nodes[ProofData.Group.nfaClose.start]? = some (.save (2 * tag + 1) next) := by
      have st : ProofData.Group.nfaClose.start = ProofData.nfa.size := pushNode_start
      rw [st]
      apply h.node (Nat.le_refl _) (high := Nat.lt_trans csize (Nat.lt_trans bsize fsize))
      rw [ProofData.Group.get]
      simp only [show ¬ base.size < ProofData.nfa.size from Nat.lt_irrefl _, dite_false,
        ite_eq_left (show base.size = ProofData.nfa.size from rfl)]; rfl
    have openNode : final.nodes[ProofData.nfa'.start]? = some (.save (2 * tag) ProofData.Group.nfaExpr.start) := by
      rw [ProofData.Group.start_eq]
      apply h.node (Nat.le_of_lt (Nat.lt_trans csize bsize)) (high := fsize)
      rw [ProofData.Group.get]
      simp [show ¬ ProofData.Group.nfaExpr.size < ProofData.nfa.size by omega,
        show ProofData.Group.nfaExpr.size ≠ ProofData.nfa.size by omega]
      rfl
    have bodyAgrees : Agrees final ProofData.Group.nfaClose.size ProofData.Group.nfaExpr := by
      apply h.sub (Nat.le_of_lt csize) (Nat.le_of_lt fsize)
      intro i li hi
      rw [ProofData.Group.get]
      simp [show ¬ i < ProofData.nfa.size by omega, show i ≠ ProofData.nfa.size by omega, hi]
    exact prepend (.save openNode) (ih _ _ .entry bodyAgrees (prepend (.save closeNode) tail))
  | @alternateLeft p q c l r _ ih =>
    cases start
    letI := ProofData.Alternate.intro' base next l r
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes _ n ProofData.nfa'.start p
    have ls := ProofData.Alternate.nfa₁_property
    have rs := ProofData.Alternate.nfa₂_property
    have fs := ProofData.Alternate.size_lt₂
    have node := alternate_node h
    have leftAgrees : Agrees final base.size ProofData.Alternate.nfa₁ := by
      apply h.sub (Nat.le_refl _) (by omega)
      intro i li hi
      rw [ProofData.Alternate.get]
      simp [Nat.not_lt.mpr (show ProofData.nfa.size ≤ i from li), hi]
    exact prepend (.left node) (ih _ _ .entry leftAgrees tail)
  | @alternateRight p q c l r _ ih =>
    cases start
    letI := ProofData.Alternate.intro' base next l r
    change Agrees final base.size ProofData.nfa' at h
    change ∃ n, Reaches final.nodes _ n ProofData.nfa'.start p
    have ls := ProofData.Alternate.nfa₁_property
    have rs := ProofData.Alternate.nfa₂_property
    have fs := ProofData.Alternate.size_lt₂
    have node := alternate_node h
    have rightAgrees : Agrees final ProofData.Alternate.nfa₁.size ProofData.Alternate.nfa₂ := by
      apply h.sub (Nat.le_of_lt ls) (Nat.le_of_lt fs)
      intro i li hi
      rw [ProofData.Alternate.get]
      simp [show ¬ i < ProofData.nfa.size by omega, Nat.not_lt.mpr li, hi]
    exact prepend (.right node) (ih _ _ .entry rightAgrees tail)
  | @concat p m q c d l r _ _ ihl ihr =>
    cases start
    letI := ProofData.Concat.intro' base next l r
    change Agrees final base.size ProofData.nfa' at h
    have rs := ProofData.Concat.nfa₂_property
    have fs := ProofData.Concat.size₂_lt
    have rightAgrees : Agrees final base.size ProofData.Concat.nfa₂ := by
      apply h.sub (Nat.le_refl _) (Nat.le_of_lt fs)
      intro i li hi
      rw [ProofData.Concat.get]
      simp [Nat.not_lt.mpr (show ProofData.nfa.size ≤ i from li), hi]
    have leftAgrees : Agrees final ProofData.Concat.nfa₂.size
        (ProofData.Concat.nfa₂.pushRegex ProofData.Concat.nfa₂.start l) := by
      change Agrees final ProofData.Concat.nfa₂.size
        (ProofData.Concat.nfa₂.pushRegex ProofData.Concat.nfa₂.start ProofData.Concat.e₁)
      rw [← ProofData.Concat.eq_push]
      exact fun i li hi => h i (Nat.le_trans (Nat.le_of_lt rs) li) hi
    exact ihl _ _ .entry leftAgrees (ihr _ _ .entry rightAgrees tail)
  | @loopEpsilon p greedy body =>
    cases start with
    | entry =>
      letI := ProofData.Star.intro' base next false greedy body
      change Agrees final base.size ProofData.nfa' at h
      change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
      obtain ⟨entry, back⟩ := loop_nodes h
      change final.nodes[ProofData.nfa'.start]? = some
        (if false = true then .epsilon ProofData.Star.nfaExpr.start
         else if body.mustConsume = true then .epsilon base.size else ProofData.Star.split) at entry
      by_cases consumes : body.mustConsume = true
      · have jump : final.nodes[ProofData.nfa'.start]? = some (.epsilon base.size) := by
          simpa [consumes] using entry
        exact prepend (.epsilon jump) (prepend (split_edges back).2 tail)
      · have split : final.nodes[ProofData.nfa'.start]? = some ProofData.Star.split := by
          simpa [consumes] using entry
        exact prepend (split_edges split).2 tail
    | back required =>
      letI := ProofData.Star.intro' base next required greedy body
      change Agrees final base.size ProofData.nfa' at h
      exact prepend (split_edges (loop_nodes h).2).2 tail
  | @loopConcat p m q c d required greedy body _ _ ihb iht =>
    have runBody (req : Bool) (agree : Agrees final base.size (base.pushRegex next (.loop req greedy body))) := by
      letI := ProofData.Star.intro' base next req greedy body
      change Agrees final base.size ProofData.nfa' at agree
      exact ihb _ _ .entry (loop_body_agrees agree) (iht base next (.back req) agree tail)
    cases start with
    | entry =>
      letI := ProofData.Star.intro' base next required greedy body
      change Agrees final base.size ProofData.nfa' at h
      change ∃ n, Reaches final.nodes r n ProofData.nfa'.start p
      obtain ⟨entry, back⟩ := loop_nodes h
      change final.nodes[ProofData.nfa'.start]? = some
        (if required = true then .epsilon ProofData.Star.nfaExpr.start
         else if body.mustConsume = true then .epsilon base.size else ProofData.Star.split) at entry
      by_cases req : required = true
      · have jump : final.nodes[ProofData.nfa'.start]? = some (.epsilon ProofData.Star.nfaExpr.start) := by
          simpa [req] using entry
        exact prepend (.epsilon jump) (runBody required h)
      · by_cases consumes : body.mustConsume = true
        · have jump : final.nodes[ProofData.nfa'.start]? = some (.epsilon base.size) := by
            simpa [req, consumes] using entry
          exact prepend (.epsilon jump) (prepend (split_edges back).1 (runBody required h))
        · have split : final.nodes[ProofData.nfa'.start]? = some ProofData.Star.split := by
            simpa [req, consumes] using entry
          exact prepend (split_edges split).1 (runBody required h)
    | back req =>
      letI := ProofData.Star.intro' base next req greedy body
      change Agrees final base.size ProofData.nfa' at h
      exact prepend (split_edges (loop_nodes h).2).1 (runBody req h)

/-- A capture derivation extends any accepting continuation of the compiled
fragment. Only the nodes newly allocated by the fragment have to agree. -/
private theorem captures_reaches {s : String} {e : Expr} {p q r : s.Pos}
    {c : CaptureGroups s} (cap : e.Captures p q c) {final base : NFA} {next len : Nat}
    (h : Agrees final base.size (base.pushRegex next e))
    (tail : Reaches final.nodes r len next q) :
    ∃ n, Reaches final.nodes r n (base.pushRegex next e).start p :=
  captures_reaches_from cap final base next .entry h ⟨len, tail⟩

/-- The production backtracking tree has a leaf at every endpoint of an
expression capture derivation. The leaf need not have the same captures. -/
theorem captures_explore_has_endpoint {s : String} {e : Expr} {p q : s.Pos}
    {c : CaptureGroups s} (h : e.Captures p q c) :
    ∃ slots, (q, slots) ∈ (tree e p).leaves := by
  have agrees : Agrees (NFA.compile e) NFA.done.size (NFA.compile e) := by
    intro i _ hi
    exact getElem?_pos (NFA.compile e).nodes i hi
  have done : (NFA.compile e).nodes[0]? = some .done := by
    rw [getElem?_pos (NFA.compile e).nodes 0
      (Nat.lt_trans (by decide : 0 < NFA.done.size) pushRegex_size_lt)]
    congr 1
    exact pushRegex_get_lt 0 (by decide)
  obtain ⟨_, reach⟩ := captures_reaches h (base := NFA.done) (next := 0) agrees (.done done)
  exact reach.explore_has_endpoint

end Regex.NFA.Semantics.Backtracking

end