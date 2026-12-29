module

public import RegexCorrectnessVibe.ExprTree.Basic
public import RegexCorrectnessVibe.Backtracking.Search
import all RegexCorrectnessVibe.ExprTree.Basic
import RegexCorrectnessVibe.ExprTree.Layout
import RegexCorrectnessVibe.ExprTree.Captures
import all RegexCorrectnessVibe.ExprTree.Primitive
import all RegexCorrectnessVibe.ExprTree.Fragment
import all RegexCorrectnessVibe.ExprTree.Compose
import all RegexCorrectnessVibe.ExprTree.Layout
import all Regex.NFA.Compile.Basic
import all Regex.NFA.Compile.ProofData.Basic
import all Regex.NFA.Basic
import all Regex.Data.Expr.Basic

open Regex NFA.Semantics.Backtracking
open Regex.NFA.Compile.ProofData (Star)

public section
namespace Regex.Data.Expr.Ordered
namespace Direct

private def Certificate {s : String} (code : Array NFA.Node) (base : NFA) (out : Nat) (e : Expr) : Prop :=
  ∃ b : Body code out (eval (s := s) e),
    b.entry = (base.pushRegex out e).start ∧
    ∀ j, b.region j ↔ interval base.size (base.pushRegex out e).size j

private theorem retarget {s : String} {code : Array NFA.Node} {out out'} {f : Meaning s}
    (h : out = out') (b : Body code out f) :
    ∃ b' : Body code out' f, b'.entry = b.entry ∧ b'.region = b.region := by
  subst out'; exact ⟨b,rfl,rfl⟩

private theorem atomFacts {code : Array NFA.Node} {base : NFA} {node : NFA.Node}
    (fits : Fits code base.size (base.pushNode node)) :
    base.size < code.size ∧ code[base.size]? = some node := by
  have lt : base.size < (base.pushNode node).size := by simp
  exact ⟨fits.bound (Nat.le_refl _) lt, (fits _ (Nat.le_refl _) lt).trans (get_push_new _ _)⟩

private theorem atomRegion (base : NFA) (node : NFA.Node) (j : Nat) :
    j = base.size ↔ interval base.size (base.pushNode node).size j := by
  simp only [interval, NFA.pushNode_size]
  omega

private theorem certify {s : String} (e : Expr) (code : Array NFA.Node) (base : NFA) (out : Nat)
    (outLt : out < base.size) (fits : Fits code base.size (base.pushRegex out e)) :
    Certificate (s := s) code base out e := by
  induction e generalizing base out with
  | empty =>
    have facts := atomFacts (node := .fail) fits
    exact ⟨Body.empty facts.2 facts.1 (Nat.ne_of_lt outLt), NFA.pushNode_start.symm, atomRegion _ _⟩
  | epsilon =>
    have facts := atomFacts (node := .epsilon out) fits
    exact ⟨Body.epsilon facts.2 facts.1 (Nat.ne_of_lt outLt), NFA.pushNode_start.symm, atomRegion _ _⟩
  | anchor a =>
    have facts := atomFacts (node := .anchor a out) fits
    exact ⟨Body.anchor facts.2 facts.1 (Nat.ne_of_lt outLt), NFA.pushNode_start.symm, atomRegion _ _⟩
  | char c =>
    have facts := atomFacts (node := .char c out) fits
    exact ⟨Body.char facts.2 facts.1 (Nat.ne_of_lt outLt), NFA.pushNode_start.symm, atomRegion _ _⟩
  | classes cs =>
    have facts := atomFacts (node := .sparse cs out) fits
    exact ⟨Body.classes facts.2 facts.1 (Nat.ne_of_lt outLt), NFA.pushNode_start.symm, atomRegion _ _⟩
  | group tag e ih =>
    let closing := base.pushNode (.save (2 * tag + 1) out)
    let middle := closing.pushRegex base.size e
    let part := middle.pushNode (.save (2 * tag) middle.start)
    have pe : base.pushRegex out (.group tag e) = part := by
      rw [NFA.pushRegex]
      simp only [NFA.pushNode_start]
      rfl
    rw [pe] at fits
    change Fits code base.size part at fits
    have bc : closing.size = base.size + 1 := NFA.pushNode_size
    have cm : closing.size < middle.size := NFA.pushRegex_size_lt
    have mp : part.size = middle.size + 1 := NFA.pushNode_size
    have epos : part.start = middle.size := NFA.pushNode_start
    have fm : Fits code closing.size middle := fits.clip (by omega) (by omega)
      (fun j _ h => get_push_prefix _ _ _ h)
    obtain ⟨b, be, br⟩ := ih closing base.size (by omega) fm
    change b.entry = middle.start at be
    change ∀ j, b.region j ↔ interval closing.size middle.size j at br
    have oc : part.start ≠ base.size := by omega
    have ob : ¬ b.region part.start := by rw [br, epos]; exact fun h => Nat.lt_irrefl _ h.2
    have co : out ≠ base.size := Nat.ne_of_lt outLt
    have oo : out ≠ part.start := by omega
    have bo : ¬ b.region out := fun h => Nat.not_lt_of_ge ((br _).mp h).1 (by omega)
    have openBound : part.start < code.size := fits.bound (by omega) (by omega)
    have closeBound : base.size < code.size := fits.bound (Nat.le_refl _) (by omega)
    have openNode : code[part.start]? = some (.save (2 * tag) b.entry) := by
      rw [fits _ (by omega) (by omega), epos, get_push_new, be]
    have closeNode : code[base.size]? = some (.save (2 * tag + 1) out) := by
      rw [fits _ (Nat.le_refl _) (by omega), get_push_prefix middle _ _ (by omega),
        get_regex_prefix closing _ _ _ (by omega), get_push_new]
    have regionEq (j : Nat) : j = part.start ∨ j = base.size ∨ b.region j ↔ interval base.size part.size j := by
      rw [br, epos]; simp only [interval]; omega
    have outOutside : ¬ b.groupRegion part.start out := fun h => h.elim oo (fun h => h.elim co bo)
    rw [Certificate, pe]
    exact ⟨Body.group b ob oc outOutside openNode closeNode openBound closeBound, rfl, regionEq⟩
  | alternate l r il ir =>
    let left := base.pushRegex out l
    let right := left.pushRegex out r
    let part := right.pushNode (.split left.start right.start)
    change Fits code base.size part at fits
    have bl : base.size < left.size := NFA.pushRegex_size_lt
    have lr : left.size < right.size := NFA.pushRegex_size_lt
    have rp : part.size = right.size + 1 := NFA.pushNode_size
    have start : part.start = right.size := NFA.pushNode_start
    have fr : Fits code left.size right := fits.clip (by omega) (by omega)
      (fun j _ h => get_push_prefix _ _ _ h)
    have fl : Fits code base.size left := fits.clip (Nat.le_refl _) (by omega)
      (fun j _ h => (get_push_prefix right _ _ (by omega)).trans (get_regex_prefix left _ _ _ h))
    obtain ⟨a, ae, ar⟩ := il base out outLt fl
    obtain ⟨b, be, br⟩ := ir left out (by omega) fr
    change a.entry = left.start at ae
    change b.entry = right.start at be
    change ∀ j, a.region j ↔ interval base.size left.size j at ar
    change ∀ j, b.region j ↔ interval left.size right.size j at br
    have dj (j) (ha : a.region j) : ¬ b.region j := fun hb =>
      Nat.not_lt_of_ge ((br j).mp hb).1 ((ar j).mp ha).2
    have exa : ¬ a.region part.start := by rw [ar, start]; exact fun h => Nat.not_lt_of_ge (Nat.le_of_lt lr) h.2
    have exb : ¬ b.region part.start := by rw [br, start]; exact fun h => Nat.lt_irrefl _ h.2
    have ne : out ≠ part.start := by omega
    have bd : part.start < code.size := fits.bound (by omega) (by omega)
    have node : code[part.start]? = some (.split a.entry b.entry) := by
      rw [fits _ (by omega) (by omega), start, get_push_new, ae, be]
    have regionEq (j : Nat) : j = part.start ∨ a.region j ∨ b.region j ↔ interval base.size part.size j := by
      rw [ar, br, start]; simp only [interval]; omega
    exact ⟨Body.alternate a b exa exb ne dj node bd, rfl, regionEq⟩
  | concat l r il ir =>
    let right := base.pushRegex out r
    let part := right.pushRegex right.start l
    change Fits code base.size part at fits
    have rightLt : base.size < right.size := NFA.pushRegex_size_lt
    have partLt : right.size < part.size := NFA.pushRegex_size_lt
    have fr : Fits code base.size right := fits.clip (Nat.le_refl _) (Nat.le_of_lt partLt)
      fun j _ h => get_regex_prefix right right.start l j h
    have fl : Fits code right.size part := fun j a b => fits j (by omega) b
    obtain ⟨b,hbe,hbr⟩ := ir base out outLt fr
    obtain ⟨a0,hae0,har0⟩ := il right right.start start_lt fl
    obtain ⟨a,hae,har⟩ := retarget hbe.symm a0
    have ha (j) : a.region j ↔ interval right.size part.size j := by rw [har]; exact har0 j
    have hb (j) : b.region j ↔ interval base.size right.size j := hbr j
    have ae : a.entry = part.start := hae.trans hae0
    have adj (j) (h : a.region j) : ¬ b.region j := by
      have a' := (ha j).mp h
      intro hh; have b' := (hb j).mp hh
      exact Nat.not_lt_of_ge a'.1 b'.2
    have ai : a.region a.entry := (ha _).mpr ⟨ae ▸ start_ge, ae ▸ start_lt⟩
    let c : Body code out (eval (s := s) (.concat l r)) := {
      entry := a.entry
      region := fun j => a.region j ∨ b.region j
      backOutside := by
        have hb' : ¬ b.region out := b.backOutside
        intro h; rcases h with h|h
        · exact Nat.not_lt_of_ge ((ha _).mp h).1 (Nat.lt_trans outLt rightLt)
        · exact hb' h
      marked := catMarked a
      markedOutside := by
        intro mark u v eq h
        cases mark with
        | here => exact h
        | left k =>
          refine ⟨a.markedOutside (fun j hj => eq j (Or.inl hj)) h.1, ?_⟩
          exact (eq b.entry (Or.inr ((hb _).mpr ⟨hbe ▸ start_ge, hbe ▸ start_lt⟩))).mp h.2
        | right k => exact ⟨fresh_congr (fun j hj => eq j (Or.inl hj)) h.1,
                              b.markedOutside (fun j hj => eq j (Or.inr hj)) h.2⟩
      correct := by
        intro p seen slots m v ready K cont
        apply cat_correct b a adj ai p seen slots m v ready K
        exact cont
    }
    refine ⟨c,ae,?_⟩
    intro j
    change a.region j ∨ b.region j ↔ interval base.size part.size j
    rw [ha, hb]
    simp only [interval]
    omega
  | loop req g e ih =>
    let _ := Star.intro' base out req g e
    let bottom := base.pushNode .fail
    let codeBody := bottom.pushRegex base.size e
    let part := base.pushRegex out (.loop req g e)
    change Fits code base.size part at fits
    have bot : bottom.size = base.size + 1 := NFA.pushNode_size
    have sz : part.size = codeBody.size + 1 := Star.size_eq_nfaExpr_plus_one
    have start : part.start = codeBody.size := Star.start_eq
    have loB : bottom.size < codeBody.size := NFA.pushRegex_size_lt
    obtain ⟨getE,getR,getB⟩ := loopLayout base out req g e
    have fBody : Fits code bottom.size codeBody := fits.clip (by omega) (by omega) getB
    obtain ⟨b,hbe,hbr⟩ := ih bottom base.size (by omega) fBody
    change ∀ j, b.region j ↔ interval bottom.size codeBody.size j at hbr
    change b.entry = codeBody.start at hbe
    change part.nodes[part.start]? = _ at getE
    change part.nodes[base.size]? = _ at getR
    have outside : ¬ b.region part.start := by
      rw [hbr, start]; exact fun h => Nat.lt_irrefl _ h.2
    have ne : part.start ≠ base.size := by omega
    have ed : part.start < code.size := fits.bound (by omega) (by omega)
    have rd : base.size < code.size := fits.bound (Nat.le_refl _) (by omega)
    have nodeR : code[base.size]? = some (if g then .split b.entry out else .split out b.entry) := by
      rw [fits _ (Nat.le_refl _) (by omega), getR, hbe]
      rfl
    have nodeE : code[part.start]? = some (if req then .epsilon b.entry
        else if e.mustConsume then .epsilon base.size else if g then .split b.entry out else .split out b.entry) := by
      rw [fits _ (by omega) (by omega), getE, hbe]
      rfl
    let c : Body code out (eval (s := s) (.loop req g e)) := {
      entry := part.start
      region := b.loopRegion part.start
      backOutside := by
        intro h
        rcases h with h | h | h
        · omega
        · omega
        · have h' := (hbr _).mp h
          exact Nat.not_lt_of_ge h'.1 (by omega)
      marked := b.loopMarked part.start
      markedOutside := by
        intro mark u v eq h
        exact ⟨fun hv => h.1 ((eq _ (Or.inl rfl)).mpr hv),
          (eq _ (Or.inr (Or.inl rfl))).mp h.2.1,
          b.markedOutside (fun j hj => eq j (Or.inr (Or.inr hj))) h.2.2⟩
      correct := by
        intro p seen slots m v ready K cont
        have prog : e.mustConsume = true → ∀ (p : s.Pos) m x, x ∈ (eval e p m).leaves → p < x.stop := by
          exact eval_mustConsume
        exact loop_correct b req g e.mustConsume outside ne ed rd nodeR nodeE prog p seen slots m v ready K cont
    }
    refine ⟨c,rfl,?_⟩
    intro j
    change j = part.start ∨ j = base.size ∨ b.region j ↔ interval base.size part.size j
    rw [hbr, start]
    simp only [interval]
    omega

theorem compile_run {s : String} (e : Expr) (p : s.Pos) :
    Regex.NFA.Semantics.Backtracking.tree e p =
      (eval e p none).bind (fun x => .done (x.stop, historySlots x.writes)) := by
  let nfa := NFA.compile e
  have hfit : Fits nfa.nodes NFA.done.size nfa := fun _ _ _ => rfl
  obtain ⟨b,he,hr⟩ := certify (s := s) e nfa.nodes NFA.done 0 (by decide) hfit
  change run nfa.nodes nfa.start p [] (fun _ => none) = _
  change b.entry = nfa.start at he
  rw [← he]
  apply b.correct _ _ _ none ⟨List.nodup_nil, by simp⟩ (by simp [Fresh])
  intro x _ after _ post
  have outside : ¬ b.region 0 := by
    rw [hr]
    exact fun h => Nat.not_succ_le_zero _ h.1
  have fresh : 0 ∉ after := by
    rcases post with ⟨_,_,_,pres⟩|⟨_,_,_,_,clean⟩
    · exact fun h => List.not_mem_nil ((pres 0 outside).mp h)
    · exact fun h => clean 0 h outside
  have node : nfa.nodes[0]? = some .done := by
    have h := get_regex_prefix NFA.done 0 e 0 (by decide)
    exact h.trans rfl
  exact run_done node fresh

end Direct

/-- The complete anchored tree, including failed branches and duplicate successes. -/
theorem tree_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    ((tree e p).bind fun (q, writes) => .done (q, historySlots writes)) =
      Regex.NFA.Semantics.Backtracking.tree e p := by
  rw [Direct.compile_run, tree, Direct.bind_assoc]
  rfl

theorem leaves_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).leaves.map (fun (q, w) => (q, historySlots w)) =
      (NFA.Semantics.Backtracking.tree e p).leaves := by
  have project (t : Tree (s.Pos × Writes s)) :
      (t.bind (fun (q, w) => .done (q, historySlots w))).leaves =
        t.leaves.map (fun (q, w) => (q, historySlots w)) := by
    induction t with
    | fail | done => rfl
    | fork l r ihl ihr =>
      simp only [Tree.bind, Tree.leaves, ihl, ihr, List.map_append]
  rw [← project]
  exact congrArg Tree.leaves (tree_compile_eq e p)


theorem first_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).first.map (fun (q, w) => (q, historySlots w)) =
      firstAt (NFA.compile e).nodes (NFA.compile e).start p := by
  have project (t : Tree (s.Pos × Writes s)) :
      (t.bind (fun (q, w) => .done (q, historySlots w))).first =
        t.first.map (fun (q, w) => (q, historySlots w)) := by
    induction t with
    | fail | done => rfl
    | fork l r ihl ihr =>
      simp only [Tree.bind, Tree.first, ihl, ihr]
      cases l.first <;> rfl
  rw [← project, tree_compile_eq, NFA.Semantics.Backtracking.tree_first_eq_firstAt]

end Regex.Data.Expr.Ordered
