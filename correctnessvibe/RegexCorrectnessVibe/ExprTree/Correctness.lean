module

public import RegexCorrectnessVibe.ExprTree.Compile
public import RegexCorrectnessVibe.Backtracking.Search
import all RegexCorrectnessVibe.ExprTree.Basic
import all RegexCorrectnessVibe.ExprTree.Compile
import all RegexCorrectnessVibe.ExprTree.Simulation
import all Regex.NFA.Compile.ProofData.Basic

open Regex.NFA.Compile.ProofData
open Regex.NFA.Compile.ProofData (nfa')
open Regex.NFA.Compile.ProofData renaming nfa → baseNfa

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree Slots historySlots firstAt)

public section

namespace Regex.Data.Expr.Ordered

private inductive At (final : NFA) (labels : Array Key) : Continuation → Nat → Prop where
  | accept : LabelAt final labels 0 ⟨[], .accept⟩ .done → At final labels [(⟨[], .accept⟩, .accept)] 0
  | expr {base : NFA} {next addr e k} : Compiled final labels base next addr e →
    At final labels k next → At final labels (enter addr e k) (base.pushRegex next e).start
  | close {pc next addr tag k} : LabelAt final labels pc ⟨addr, .close⟩ (.save (2 * tag + 1) next) →
    At final labels k next → At final labels ((⟨addr, .close⟩, .closeGroup tag) :: k) pc
  | back {base : NFA} {pc next addr greedy e k} :
    LabelAt final labels pc ⟨addr, .backedge⟩ (branch greedy (base.pushRegex pc e).start next) →
    Compiled final labels base pc (false :: addr) e → At final labels k next →
    At final labels ((⟨addr, .backedge⟩, .loopBackedge greedy e) :: k) pc

private def Head (final : NFA) (labels : Array Key) (k : Continuation) (pc : Nat) : Prop :=
  ∃ key action rest node, k = (key, action) :: rest ∧ LabelAt final labels pc key node ∧
    StepMatches (At final labels) (expand key action rest) node

private theorem matchedChoice {final : NFA} {labels : Array Key} {greedy : Bool} {l r : Continuation} {i j : Nat}
    (hl : At final labels l i) (hr : At final labels r j) :
    StepMatches (At final labels) (orderedChoice greedy l r) (branch greedy i j) := by
  cases greedy
  · exact .choice hr hl
  · exact .choice hl hr

private theorem enter_matches {final base : NFA} {labels : Array Key} {next : Nat} {addr : Address} {e : Expr}
    {k : Continuation} (h : Compiled final labels base next addr e) (hk : At final labels k next) :
    Head final labels (enter addr e k) (base.pushRegex next e).start := by
  induction e generalizing base next addr k with
  | empty => exact ⟨_, _, _, _, rfl, labelAtom h, .reject⟩
  | epsilon => exact ⟨_, _, _, _, rfl, labelAtom h, .epsilon hk⟩
  | anchor => exact ⟨_, _, _, _, rfl, labelAtom h, .anchor hk⟩
  | char => exact ⟨_, _, _, _, rfl, labelAtom h, .char hk⟩
  | classes => exact ⟨_, _, _, _, rfl, labelAtom h, .classes hk⟩
  | concat l r ihl _ => exact ihl h.concat.2 (.expr h.concat.1 hk)
  | group tag e _ =>
    obtain ⟨hc, hb, he⟩ := h.group
    have eq : (base.pushNode (.save (2 * tag + 1) next)).start = base.size := NFA.pushNode_start
    exact ⟨_, _, _, _, rfl, he, .save (.expr hb (eq ▸ At.close hc hk))⟩
  | alternate l r _ _ =>
    obtain ⟨hl, hr, he⟩ := h.alternate
    exact ⟨_, _, _, _, rfl, he, .choice (.expr hl hk) (.expr hr hk)⟩
  | loop required greedy body _ =>
    let _ : Star := Star.intro' base next required greedy body
    have hw : Compiled final labels baseNfa next addr (.loop Star.required Star.greedy Star.e') := h
    obtain ⟨he, hh, hb⟩ := hw.loop
    have back : At final labels ((⟨addr, .backedge⟩, .loopBackedge greedy body) :: k) base.size :=
      .back hh hb hk
    let pre := base.pushNode .fail
    have again : At final labels (enter (false :: addr) body
        ((⟨addr, .backedge⟩, .loopBackedge greedy body) :: k)) (pre.pushRegex base.size body).start :=
      At.expr hb back
    refine ⟨_, _, _, _, rfl, he, ?_⟩
    change StepMatches _ (expand ⟨addr, .entry⟩ (.loopEntry required greedy body) k)
      (if required then .epsilon (pre.pushRegex base.size body).start
       else if body.mustConsume then .epsilon base.size
       else branch greedy (pre.pushRegex base.size body).start next)
    by_cases hreq : required = true
    · simpa [expand, hreq] using StepMatches.epsilon again
    · by_cases hm : body.mustConsume = true
      · simpa [expand, hreq, hm] using StepMatches.epsilon back
      · simpa [expand, hreq, hm] using matchedChoice (greedy := greedy) again hk

private theorem At.head {final : NFA} {labels : Array Key} {k : Continuation} {pc : Nat}
    (h : At final labels k pc) : Head final labels k pc := by
  cases h with
  | accept h => exact ⟨_, _, _, _, rfl, h, .accept⟩
  | expr h hk => exact enter_matches h hk
  | close h hk => exact ⟨_, _, _, _, rfl, h, .save hk⟩
  | back h hb hk => exact ⟨_, _, _, _, rfl, h, matchedChoice (.expr hb (.back h hb hk)) hk⟩

private theorem compile_at (e : Expr) :
    At (NFA.compile e) (compiledLabels e) (enter [] e [(⟨[], .accept⟩, .accept)]) (NFA.compile e).start := by
  refine .expr (compiled_root e) (.accept ?_)
  constructor
  · rw [NFA.compile, get_prefix (baseNfa := NFA.done) (show 0 < NFA.done.size by decide)]
    rfl
  · simp [compiledLabels, Array.getElem?_append_left]

private theorem simulation (final : NFA) (labels : Array Key) (nd : labels.toList.Nodup) :
    Simulation (At final labels) labels final.nodes where
  unique := nd
  step h := by
    obtain ⟨key, action, rest, node, eq, ⟨hi, hk⟩, hs⟩ := h.head
    exact ⟨key, action, rest, node, eq, hk, hi, hs⟩

/-- Replaying capture writes on the Expr leaves gives the entire compiled
NFA tree, preserving failed branches and the order and multiplicity of successes. -/
theorem tree_compile_eq {s : String} (e : Expr) (p : s.Pos) :
    (tree e p).bind (fun (q, writes) => .done (q, NFA.Semantics.Backtracking.historySlots writes)) =
      NFA.Semantics.Backtracking.tree e p := by
  have nd : (⟨[], .accept⟩ :: keys [] e).Nodup :=
    List.nodup_cons.mpr ⟨fun h => keys_no_accept h rfl, syntax_keys_nodup [] e⟩
  have avail : Available (compiledLabels e) (⟨[], .accept⟩ :: keys [] e) [] := by
    intro i key hi
    rw [← Array.getElem?_toList] at hi
    exact iff_of_true ((labels_perm e).mem_iff.mp (List.mem_of_getElem? hi)) (by simp)
  exact run_eq_explore (simulation _ _ ((labels_perm e).nodup_iff.mpr nd)) nd avail
    (compile_at e) avail nd (by simp) (by simp) (Nat.le_refl _)

private theorem project_first {s : String} (t : Tree (Result s)) :
    (project t).first = t.first.map (fun (q, writes) => (q, historySlots writes)) := by
  induction t with
  | fail | done => rfl
  | fork l r ihl ihr =>
    change ((project l).first <|> (project r).first) =
      (l.first <|> r.first).map _
    rw [ihl, ihr]
    cases l.first <;> rfl

private theorem project_leaves {s : String} (t : Tree (Result s)) :
    (project t).leaves = t.leaves.map (fun (q, writes) => (q, historySlots writes)) := by
  induction t with
  | fail | done => rfl
  | fork l r ihl ihr =>
    change (project l).leaves ++ (project r).leaves = (l.leaves ++ r.leaves).map _
    rw [ihl, ihr, List.map_append]

theorem first_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (tree e p).first.map (fun (q, writes) => (q, historySlots writes)) =
      firstAt (NFA.compile e).nodes (NFA.compile e).start p := by
  rw [← project_first]
  exact congrArg Tree.first (tree_compile_eq e p)

theorem leaves_compile_eq {s : String} (e : Expr) (p : Pos s) :
    (tree e p).leaves.map (fun (q, writes) => (q, historySlots writes)) =
      (NFA.Semantics.Backtracking.tree e p).leaves := by
  rw [← project_leaves]
  exact congrArg Tree.leaves (tree_compile_eq e p)

end Regex.Data.Expr.Ordered

end