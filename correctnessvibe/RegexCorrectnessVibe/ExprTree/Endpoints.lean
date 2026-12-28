module

public import RegexCorrectnessVibe.ExprTree.Captures
public import RegexCorrectnessVibe.ExprTree.Correctness
import all RegexCorrectnessVibe.ExprTree.Compile
import all RegexCorrectnessVibe.ExprTree.Reachability
import all Regex.NFA.Compile.ProofData.Basic

open Regex.NFA.Compile.ProofData
open Regex.NFA.Compile.ProofData (nfa')
open Regex.NFA.Compile.ProofData renaming nfa → baseNfa

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Edge Reaches Tree)

public section

namespace Regex.Data.Expr.Ordered

private structure Segment {s : String} (code : NFA) (i : Nat) (p : Pos s) (j : Nat) (q : Pos s) : Prop where
  extend : ∀ {n endPos}, Reaches code.nodes endPos n j q →
    ∃ m, Reaches code.nodes endPos m i p

private theorem Segment.trans {s : String} {code : NFA} {i j k : Nat} {p q r : Pos s}
    (h : Segment code i p j q) (g : Segment code j q k r) : Segment code i p k r := by
  constructor
  intro n last tail
  obtain ⟨_, tail⟩ := g.extend tail
  exact h.extend tail

private theorem Segment.edge {s : String} {code : NFA} {i j : Nat} {p q : Pos s}
    (h : Edge code.nodes i p j q) : Segment code i p j q :=
  ⟨fun tail => ⟨_, .step h tail⟩⟩

private theorem branch_repeat {s : String} {code : Array NFA.Node} {pc body next : Nat}
    {greedy : Bool} {p : Pos s} (h : code[pc]? = some (branch greedy body next)) :
    Edge code pc p body p := by
  cases greedy
  · exact .right h
  · exact .left h

private theorem branch_exit {s : String} {code : Array NFA.Node} {pc body next : Nat}
    {greedy : Bool} {p : Pos s} (h : code[pc]? = some (branch greedy body next)) :
    Edge code pc p next p := by
  cases greedy
  · exact .left h
  · exact .right h

private inductive Source (final : NFA) (labels : Array Key) : Expr → Nat → Nat → Prop where
  | entry {base : NFA} {next addr e} : Compiled final labels base next addr e →
    Source final labels e (base.pushRegex next e).start next
  | back {pre : NFA} {pc next addr greedy e} :
    LabelAt final labels pc ⟨addr, .backedge⟩ (branch greedy (pre.pushRegex pc e).start next) →
    Compiled final labels pre pc (false :: addr) e → Source final labels (.loop false greedy e) pc next

private theorem capture_segment {s : String} {final : NFA} {labels : Array Key} {e : Expr} {p q : Pos s}
    {g : CaptureGroups s} (cap : e.Captures p q g) {i j : Nat} (src : Source final labels e i j) :
    Segment final i p j q := by
  induction cap generalizing i j with
  | char hp hc => cases src with | entry h => exact .edge (.char hp (labelAtom h).1 hc)
  | sparse hp hc => cases src with | entry h => exact .edge (.classes hp (labelAtom h).1 hc)
  | epsilon => cases src with | entry h => exact .edge (.epsilon (labelAtom h).1)
  | anchor pass => cases src with | entry h => exact .edge (.anchor (labelAtom h).1 pass)
  | group cap ih =>
    cases src with
    | @entry base next addr _ h =>
      obtain ⟨hc, hb, he⟩ := h.group
      exact (Segment.edge (.save he.1)).trans
        ((ih (.entry hb)).trans (NFA.pushNode_start ▸ Segment.edge (.save hc.1)))
  | alternateLeft cap ih =>
    cases src with
    | entry h => exact (Segment.edge (.left h.alternate.2.2.1)).trans (ih (.entry h.alternate.1))
  | alternateRight cap ih =>
    cases src with
    | entry h => exact (Segment.edge (.right h.alternate.2.2.1)).trans (ih (.entry h.alternate.2.1))
  | concat _ _ ihl ihr =>
    cases src with
    | entry h => exact (ihl (.entry h.concat.2)).trans (ihr (.entry h.concat.1))
  | @loopEpsilon p greedy e =>
    cases src with
    | back back _ => exact .edge (branch_exit back.1)
    | @entry base _ addr _ h =>
      let _ : Star := Star.intro' base j false greedy e
      have c : Compiled final labels baseNfa j addr (.loop Star.required Star.greedy Star.e') := h
      obtain ⟨he, back, _⟩ := c.loop
      have hn := he.1
      change final.nodes[(base.pushRegex j (.loop false greedy e)).start]? =
        some (if e.mustConsume then .epsilon base.size else branch greedy Star.nfaExpr.start j) at hn
      by_cases hm : e.mustConsume = true
      · simp only [hm, ite_true] at hn
        exact (Segment.edge (.epsilon hn)).trans (.edge (branch_exit back.1))
      · simp only [hm] at hn
        exact .edge (branch_exit (greedy := greedy) hn)
  | @loopConcat p m q gl gr required greedy e l r ihl ihr =>
    cases src with
    | back b body =>
      exact (Segment.edge (branch_repeat b.1)).trans ((ihl (.entry body)).trans (ihr (.back b body)))
    | @entry base _ addr _ h =>
      let _ : Star := Star.intro' base j required greedy e
      have c : Compiled final labels baseNfa j addr (.loop Star.required Star.greedy Star.e') := h
      obtain ⟨he, back, body⟩ := c.loop
      have rest : Segment final Star.nfaExpr.start p j q :=
        (ihl (.entry body)).trans (ihr (.back back body))
      have hn := he.1
      change final.nodes[(base.pushRegex j (.loop required greedy e)).start]? =
        some (if required then .epsilon Star.nfaExpr.start
         else if e.mustConsume then .epsilon base.size else branch greedy Star.nfaExpr.start j) at hn
      by_cases hr : required = true
      · subst required
        simp at hn
        exact (Segment.edge (.epsilon hn)).trans rest
      · have heq : required = false := by cases required <;> simp_all
        subst required
        simp only [Bool.false_eq_true, ite_false] at hn
        by_cases hm : e.mustConsume = true
        · simp only [hm, ite_true] at hn
          exact (Segment.edge (.epsilon hn)).trans ((Segment.edge (branch_repeat back.1)).trans rest)
        · simp only [hm] at hn
          exact (Segment.edge (branch_repeat (greedy := greedy) hn)).trans rest

/-- The ordered tree and `Expr.Captures` reach the same endpoints. The
reverse direction forgets writes, which can change when cycles are removed. -/
theorem exists_leaf_iff_captures {s : String} {e : Expr} {p q : Pos s} :
    (∃ writes, (q, writes) ∈ (tree e p).leaves) ↔ ∃ g, e.Captures p q g := by
  constructor
  · rintro ⟨_, hit⟩
    obtain ⟨g, cap, _⟩ := captures_of_mem_leaves hit
    exact ⟨g, cap⟩
  · rintro ⟨_, cap⟩
    have done : (NFA.compile e).nodes[0]? = some .done := by
      rw [NFA.compile, get_prefix (baseNfa := NFA.done) (show 0 < NFA.done.size by decide)]
      rfl
    obtain ⟨_, run⟩ := (capture_segment cap (.entry (compiled_root e))).extend (Reaches.done (q := q) done)
    obtain ⟨slots, hit⟩ := run.explore_has_endpoint
    change (q, slots) ∈ (NFA.Semantics.Backtracking.tree e p).leaves at hit
    rw [← leaves_compile_eq] at hit
    obtain ⟨⟨stop, writes⟩, leaf, eq⟩ := List.mem_map.mp hit
    have h : stop = q := congrArg Prod.fst eq
    exact ⟨writes, h ▸ leaf⟩

end Regex.Data.Expr.Ordered

end
