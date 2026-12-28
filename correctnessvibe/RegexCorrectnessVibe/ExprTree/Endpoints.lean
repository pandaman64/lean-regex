module

public import RegexCorrectnessVibe.ExprTree.Captures
public import RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Reachability

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Edge Reaches Tree)

public section

namespace Regex.Data.Expr.Ordered

private structure Segment {s : String} (code : Fragment) (i : Nat) (p : Pos s) (j : Nat) (q : Pos s) : Prop where
  extend : ∀ {n endPos}, Reaches (code.map Prod.snd) endPos n j q →
    ∃ m, Reaches (code.map Prod.snd) endPos m i p

private theorem Segment.trans {s : String} {code : Fragment} {i j k : Nat} {p q r : Pos s}
    (h : Segment code i p j q) (g : Segment code j q k r) : Segment code i p k r := by
  constructor
  intro n last tail
  obtain ⟨_, tail⟩ := g.extend tail
  exact h.extend tail

private theorem Segment.edge {s : String} {code : Fragment} {i j : Nat} {p q : Pos s}
    (h : Edge (code.map Prod.snd) i p j q) : Segment code i p j q :=
  ⟨fun tail => ⟨_, .step h tail⟩⟩

private theorem erase_label {code : Fragment} {pc : Nat} {key : Key} {node : NFA.Node}
    (h : code[pc]? = some (key, node)) : (code.map Prod.snd)[pc]? = some node := by simp [h]

private theorem single_node {code : Fragment} {base : Nat} {addr : Address} {node : NFA.Node}
    (h : Embeds code base (entry addr node)) : (code.map Prod.snd)[start base (entry addr node)]? = some node := by
  simpa [start, entry] using erase_label h.first

private theorem branch_repeat {s : String} {code : Array NFA.Node} {pc body next : Nat}
    {greedy : Bool} {p : Pos s} (h : code[pc]? = some (loopBranch greedy body next)) :
    Edge code pc p body p := by
  cases greedy
  · exact .right h
  · exact .left h

private theorem branch_exit {s : String} {code : Array NFA.Node} {pc body next : Nat}
    {greedy : Bool} {p : Pos s} (h : code[pc]? = some (loopBranch greedy body next)) :
    Edge code pc p next p := by
  cases greedy
  · exact .left h
  · exact .right h

private inductive Source (code : Fragment) : Expr → Nat → Nat → Prop where
  | entry {base next addr e} (h : Embeds code base (layout base next addr e)) :
    Source code e (start base (layout base next addr e)) next
  | back {base next addr greedy body} :
    code[base]? = some (⟨addr, .backedge⟩,
      loopBranch greedy (start (base + 1) (layout (base + 1) base (false :: addr) body)) next) →
    Embeds code (base + 1) (layout (base + 1) base (false :: addr) body) →
    Source code (.loop false greedy body) base next

private theorem captures_segment {s : String} {code : Fragment} {e : Expr} {p q : Pos s}
    {groups : CaptureGroups s} (cap : e.Captures p q groups) {i j : Nat}
    (src : Source code e i j) : Segment code i p j q := by
  induction cap generalizing i j with
  | char hp hc => cases src with | entry h => exact .edge (.char hp (single_node h) hc)
  | sparse hp hc => cases src with | entry h => exact .edge (.classes hp (single_node h) hc)
  | epsilon => cases src with | entry h => exact .edge (.epsilon (single_node h))
  | anchor pass => cases src with | entry h => exact .edge (.anchor (single_node h) pass)
  | group cap ih =>
    cases src with
    | entry h =>
      simp only [layout] at h ⊢
      exact (Segment.edge (.save (erase_label h.last))).trans
        ((ih (.entry h.left.right)).trans (.edge (.save (erase_label h.left.left.first))))
  | alternateLeft cap ih =>
    cases src with
    | entry h =>
      simp only [layout] at h ⊢
      exact (Segment.edge (.left (erase_label h.last))).trans (ih (.entry h.left.left))
  | alternateRight cap ih =>
    cases src with
    | entry h =>
      simp only [layout] at h ⊢
      exact (Segment.edge (.right (erase_label h.last))).trans (ih (.entry h.left.right))
  | concat l r ihl ihr =>
    cases src with
    | @entry base next addr _ h =>
      simp only [layout] at h ⊢
      simpa [start, Array.size_append, Nat.add_assoc] using
        (ihl (Source.entry h.right)).trans (ihr (Source.entry h.left))
  | @loopEpsilon p greedy body =>
    cases src with
    | back h _ => exact .edge (branch_exit (erase_label h))
    | entry h =>
      simp only [layout] at h ⊢
      have hn := erase_label h.last
      have back := branch_exit (p := p) (erase_label h.left.left.first)
      by_cases hc : body.mustConsume = true
      · simp only [Bool.false_eq_true, ite_false, hc, ite_true] at hn ⊢
        exact (Segment.edge (.epsilon hn)).trans (.edge back)
      · simp only [Bool.false_eq_true, ite_false, hc] at hn ⊢
        exact .edge (branch_exit (greedy := greedy) hn)
  | @loopConcat p m q gl gr required greedy body l r ihl ihr =>
    cases src with
    | back hn hbody =>
      exact (Segment.edge (branch_repeat (erase_label hn))).trans
        ((ihl (.entry hbody)).trans (ihr (.back hn hbody)))
    | entry h =>
      simp only [layout] at h ⊢
      have hn := erase_label h.last
      have hb := h.left.left.first
      have bodySeg := ihl (Source.entry h.left.right)
      have suffix := ihr (Source.back hb h.left.right)
      by_cases hr : required = true
      · simp only [hr, ite_true] at hn ⊢
        exact (Segment.edge (.epsilon hn)).trans (bodySeg.trans suffix)
      · by_cases hc : body.mustConsume = true
        · simp only [hr, hc, ite_true] at hn ⊢
          exact (Segment.edge (.epsilon hn)).trans
            ((Segment.edge (branch_repeat (erase_label hb))).trans (bodySeg.trans suffix))
        · simp only [hr, hc] at hn ⊢
          exact (Segment.edge (branch_repeat (greedy := greedy) hn)).trans (bodySeg.trans suffix)

private theorem nfa_leaf_of_captures {s : String} {e : Expr} {p q : Pos s} {g : CaptureGroups s}
    (cap : e.Captures p q g) :
    ∃ slots, (q, slots) ∈ (NFA.Semantics.Backtracking.tree e p).leaves := by
  have whole : Embeds (compiledLayout e) 0 (compiledLayout e) := by
    intro i _
    simp
  have hbody : Embeds (compiledLayout e) 1 (layout 1 0 [] e) := whole.right
  have hdone : ((compiledLayout e).map Prod.snd)[0]? = some .done := erase_label whole.left.first
  obtain ⟨n, route⟩ := (captures_segment cap (.entry hbody)).extend (.done hdone)
  have startEq : start 1 (layout 1 0 [] e) = (NFA.compile e).start := by
    rw [NFA.start, NFA.size, ← compiledLayout_nodes]
    simp [compiledLayout, start]
  rw [startEq, compiledLayout_nodes] at route
  exact route.explore_has_endpoint

/-- The old relation and the ordered tree reach exactly the same endpoints.
The reverse direction forgets captures: erasing a cycle can change writes. -/
theorem exists_leaf_iff_captures {s : String} {e : Expr} {p q : Pos s} :
    (∃ writes, (q, writes) ∈ (tree e p).leaves) ↔ ∃ groups, e.Captures p q groups := by
  constructor
  · rintro ⟨writes, hit⟩
    obtain ⟨groups, cap, _⟩ := captures_of_mem_leaves hit
    exact ⟨groups, cap⟩
  · rintro ⟨groups, cap⟩
    obtain ⟨slots, hit⟩ := nfa_leaf_of_captures cap
    rw [← leaves_compile_eq] at hit
    obtain ⟨⟨stop, writes⟩, leaf, eq⟩ := List.mem_map.mp hit
    have h : stop = q := congrArg Prod.fst eq
    rw [h] at leaf
    exact ⟨writes, leaf⟩

end Regex.Data.Expr.Ordered

end
