module

public import RegexCorrectnessVibe.ExprTree.Basic
public import Regex.NFA.Compile.Basic
import all Regex.NFA.Compile.Basic
import all Regex.NFA.Compile.ProofData.Basic
import all Regex.Data.Expr.Basic

open Regex.NFA.Compile.ProofData
open Regex.NFA.Compile.ProofData renaming nfa → baseNfa
set_option autoImplicit false

@[expose]
public section

namespace Regex.Data.Expr.Ordered

def decode (table : Array Cursor) : Regex.NFA.Node → Option Step
  | .done => some .accept
  | .fail => some .reject
  | .epsilon n => table[n]?.map Step.epsilon
  | .anchor a n => table[n]?.map (Step.anchor a)
  | .char c n => table[n]?.map (Step.char c)
  | .sparse cs n => table[n]?.map (Step.classes cs)
  | .save slot n => table[n]?.map (Step.save slot)
  | .split l r => do pure (.fork (← table[l]?) (← table[r]?))


private theorem size_labels (base : NFA) (next : Nat) (ctx : Context) (e : Expr) :
    (base.pushRegex next e).size = base.size + (cursorOrder ctx e).size := by
  induction e generalizing base next ctx with
  | empty | epsilon | anchor | char | classes => simp [NFA.pushRegex, cursorOrder]
  | group tag body ih =>
    simp [NFA.pushRegex, cursorOrder, ih (ctx := Frame.groupBody tag :: ctx), Nat.add_assoc]
  | alternate l r ihl ihr =>
    simp [NFA.pushRegex, cursorOrder, ihl (ctx := .altLeft r :: ctx), ihr (ctx := .altRight l :: ctx), Nat.add_assoc]
  | concat l r ihl ihr =>
    simp [NFA.pushRegex, cursorOrder, ihl (ctx := .concatLeft r :: ctx), ihr (ctx := .concatRight l :: ctx), Nat.add_assoc]
  | loop required greedy body ih =>
    let _ : Star := Star.intro' base next required greedy body
    change nfa'.size = base.size + (cursorOrder ctx (.loop required greedy body)).size
    rw [Star.size_eq_nfaExpr_plus_one]
    change ((base.pushNode .fail).pushRegex base.size body).size + 1 = _
    simp [cursorOrder, ih (ctx := .loopBody required greedy :: ctx), Nat.add_assoc]

/-- Over the same ctxess interval, the final machine retains the actual
compiled instructions and the corresponding syntax labels. -/
private def Fits (final : NFA) (labels : Array Cursor) (part : NFA) (lo : Nat)
    (ks : Array Cursor) : Prop :=
  ∀ i, i < ks.size → final.nodes[lo + i]? = part.nodes[lo + i]? ∧ labels[lo + i]? = ks[i]?

private theorem Fits.left {final part : NFA} {labels l r : Array Cursor} {lo : Nat}
    (h : Fits final labels part lo (l ++ r)) : Fits final labels part lo l := by
  intro i hi
  simpa only [Array.getElem?_append_left hi] using h i (by simp; omega)

private theorem Fits.right {final part : NFA} {labels l r : Array Cursor} {lo : Nat}
    (h : Fits final labels part lo (l ++ r)) : Fits final labels part (lo + l.size) r := by
  intro i hi
  have hh := h (l.size + i) (by simp; omega)
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at hh
  exact hh

private theorem Fits.rebase {final part sub : NFA} {labels ks : Array Cursor} {lo : Nat}
    (h : Fits final labels part lo ks)
    (eq : ∀ i, i < ks.size → part.nodes[lo + i]? = sub.nodes[lo + i]?) :
    Fits final labels sub lo ks := fun i hi => ⟨(h i hi).1.trans (eq i hi), (h i hi).2⟩

private theorem get_prefix {baseNfa : NFA} {next i : Nat} {e : Expr} (hi : i < baseNfa.size) :
    (baseNfa.pushRegex next e).nodes[i]? = baseNfa.nodes[i]? := by
  have hj := Nat.lt_trans hi (NFA.pushRegex_size_lt (next := next) (e := e))
  rw [getElem?_pos (baseNfa.pushRegex next e).nodes i hj, getElem?_pos baseNfa.nodes i hi]
  exact congrArg some (NFA.pushRegex_get_lt _ hi)

private theorem get_pushPrefix {baseNfa : NFA} {node : NFA.Node} {i : Nat} (hi : i < baseNfa.size) :
    (baseNfa.pushNode node).nodes[i]? = baseNfa.nodes[i]? := by
  change (baseNfa.nodes.push node)[i]? = baseNfa.nodes[i]?
  rw [Array.getElem?_push_lt (show i < baseNfa.nodes.size from hi), getElem?_pos baseNfa.nodes i hi]

private theorem Fits.single {final part : NFA} {labels : Array Cursor} {key : Cursor} {lo : Nat}
    (h : Fits final labels part lo #[key]) :
    final.nodes[lo]? = part.nodes[lo]? ∧ labels[lo]? = some key := by
  simpa using h 0 (by simp)

private def Compiled (final : NFA) (labels : Array Cursor) (base : NFA) (next : Nat)
    (ctx : Context) (e : Expr) : Prop :=
  Fits final labels (base.pushRegex next e) base.size (cursorOrder ctx e)

private theorem Compiled.concat {final base : NFA} {labels : Array Cursor} {next : Nat}
    {ctx : Context} {l r : Expr} (h : Compiled final labels base next ctx (.concat l r)) :
    Compiled final labels base next (.concatRight l :: ctx) r ∧
      Compiled final labels (base.pushRegex next r) (base.pushRegex next r).start (.concatLeft r :: ctx) l := by
  let nr := base.pushRegex next r
  change Fits final labels (nr.pushRegex nr.start l) base.size
    (cursorOrder (.concatRight l :: ctx) r ++ cursorOrder (.concatLeft r :: ctx) l) at h
  refine ⟨h.left.rebase (fun i hi => get_prefix (by rw [size_labels (ctx := .concatRight l :: ctx)]; omega)), ?_⟩
  simpa only [Compiled, size_labels base next (.concatRight l :: ctx) r] using h.right

private def LabelAt (final : NFA) (labels : Array Cursor) (pc : Nat) (k : Cursor) (node : NFA.Node) : Prop :=
  final.nodes[pc]? = some node ∧ labels[pc]? = some k

private theorem pick {final part : NFA} {labels : Array Cursor} {key : Cursor} {pc : Nat} {node : NFA.Node}
    (h : Fits final labels part pc #[key]) (hn : part.nodes[pc]? = some node) :
    LabelAt final labels pc key node := ⟨h.single.1.trans hn, h.single.2⟩

private theorem lastNode {baseNfa : NFA} {node : NFA.Node} :
    (baseNfa.pushNode node).nodes[baseNfa.size]? = some node := by simp [NFA.pushNode, NFA.size]

private def branch (greedy : Bool) (body next : Nat) : NFA.Node :=
  if greedy then .split body next else .split next body

private theorem Compiled.loop [Star] {final : NFA} {labels : Array Cursor} {ctx : Context}
    (h : Compiled final labels baseNfa next ctx (.loop Star.required Star.greedy Star.e')) :
    LabelAt final labels nfa'.start (Cursor.enter (.loop Star.required Star.greedy Star.e') ctx) Star.entry ∧
    LabelAt final labels baseNfa.size (Cursor.back Star.required Star.greedy Star.e' ctx) Star.split ∧
    Compiled final labels Star.nfaPlaceholder baseNfa.size (.loopBody Star.required Star.greedy :: ctx) Star.e' := by
  unfold Compiled at h
  rw [← Star.eq', cursorOrder] at h
  have hs := size_labels Star.nfaPlaceholder baseNfa.size (.loopBody Star.required Star.greedy :: ctx) Star.e'
  change Star.nfaExpr.size = _ at hs
  have heq : baseNfa.size + (#[Cursor.back Star.required Star.greedy Star.e' ctx] ++ cursorOrder (.loopBody Star.required Star.greedy :: ctx) Star.e').size = nfa'.start := by
    rw [Star.start_eq, hs]; simp [Star.nfaPlaceholder, Nat.add_assoc]
  have getEntry : nfa'.nodes[nfa'.start]? = some Star.entry := by
    have hi : nfa'.start < nfa'.size := by rw [Star.start_eq, Star.size_eq_nfaExpr_plus_one]; omega
    rw [getElem?_pos nfa'.nodes _ hi]
    exact congrArg some Star.get_start
  have getBack : nfa'.nodes[baseNfa.size]? = some Star.split := by
    have eq : Star.nfaPlaceholder.start = baseNfa.size := NFA.pushNode_start
    rw [← eq, getElem?_pos nfa'.nodes _ (by rw [eq]; exact size_lt)]
    exact congrArg some Star.get_placeholder_start
  refine ⟨pick (heq ▸ h.right) getEntry, pick h.left.left getBack, ?_⟩
  have bodyFit : Fits final labels nfa' Star.nfaPlaceholder.size (cursorOrder (.loopBody Star.required Star.greedy :: ctx) Star.e') := by
    simpa [Star.nfaPlaceholder] using h.left.right
  refine bodyFit.rebase ?_
  intro i hi
  let pc := Star.nfaPlaceholder.size + i
  have hb : pc < Star.nfaExpr.size := by dsimp [pc]; omega
  have ha : baseNfa.size < pc := by have := Star.nfaPlaceholder_property; dsimp [pc]; omega
  have hc : pc < nfa'.size := by rw [Star.size_eq_nfaExpr_plus_one]; omega
  change nfa'.nodes[pc]? = Star.nfaExpr.nodes[pc]?
  rw [getElem?_pos nfa'.nodes _ hc, getElem?_pos Star.nfaExpr.nodes _ hb]
  have eq := Star.get pc hc
  simp [Nat.not_lt_of_ge (Nat.le_of_lt ha), Nat.ne_of_gt ha, hb] at eq
  exact congrArg some eq

private theorem Compiled.group {final base : NFA} {labels : Array Cursor} {next tag : Nat}
    {ctx : Context} {e : Expr} (h : Compiled final labels base next ctx (.group tag e)) :
    let pre := base.pushNode (.save (2 * tag + 1) next)
    let inner := pre.pushRegex pre.start e
    LabelAt final labels base.size (Cursor.close tag e ctx) (.save (2 * tag + 1) next) ∧
    Compiled final labels pre pre.start (.groupBody tag :: ctx) e ∧
    LabelAt final labels (base.pushRegex next (.group tag e)).start (Cursor.enter (.group tag e) ctx)
      (.save (2 * tag) inner.start) := by
  let pre := base.pushNode (.save (2 * tag + 1) next)
  let inner := pre.pushRegex pre.start e
  let out := inner.pushNode (.save (2 * tag) inner.start)
  have ps : pre.size = base.size + 1 := NFA.pushNode_size
  change Fits final labels out base.size (#[Cursor.close tag e ctx] ++ cursorOrder (.groupBody tag :: ctx) e ++ #[Cursor.enter (.group tag e) ctx]) at h
  change _ ∧ _ ∧ LabelAt final labels out.start _ _
  rw [show out.start = inner.size from NFA.pushNode_start]
  have hs : inner.size = base.size + (#[Cursor.close tag e ctx] ++ cursorOrder (.groupBody tag :: ctx) e).size := by
    dsimp [inner]; rw [size_labels (ctx := .groupBody tag :: ctx), ps]; simp [Nat.add_assoc]
  have hclose := h.left.left.rebase (sub := pre) fun i hi =>
    (get_pushPrefix (baseNfa := inner) (i := base.size + i) (by have := NFA.pushRegex_size_lt (nfa := pre) (next := pre.start) (e := e); change pre.size < inner.size at this; simp at hi; omega)).trans
    (get_prefix (baseNfa := pre) (by simp at hi; omega))
  have hbody : Fits final labels out pre.size (cursorOrder (.groupBody tag :: ctx) e) := by
    simpa [ps] using h.left.right
  exact ⟨pick hclose lastNode, hbody.rebase (fun i hi => get_pushPrefix (by rw [hs]; simp; omega)),
    pick (hs.symm ▸ h.right) lastNode⟩

private theorem Compiled.alternate {final base : NFA} {labels : Array Cursor} {next : Nat}
    {ctx : Context} {l r : Expr} (h : Compiled final labels base next ctx (.alternate l r)) :
    let left := base.pushRegex next l
    let right := left.pushRegex next r
    Compiled final labels base next (.altLeft r :: ctx) l ∧
    Compiled final labels left next (.altRight l :: ctx) r ∧
    LabelAt final labels (base.pushRegex next (.alternate l r)).start (Cursor.enter (.alternate l r) ctx) (.split left.start right.start) := by
  let left := base.pushRegex next l
  let right := left.pushRegex next r
  let out := right.pushNode (.split left.start right.start)
  have ls : left.size = base.size + (cursorOrder (.altLeft r :: ctx) l).size := size_labels ..
  have rs : right.size = left.size + (cursorOrder (.altRight l :: ctx) r).size := size_labels ..
  change Fits final labels out base.size (cursorOrder (.altLeft r :: ctx) l ++ cursorOrder (.altRight l :: ctx) r ++ #[Cursor.enter (.alternate l r) ctx]) at h
  change _ ∧ _ ∧ LabelAt final labels out.start _ _
  rw [show out.start = right.size from NFA.pushNode_start]
  have hb : Fits final labels out left.size (cursorOrder (.altRight l :: ctx) r) := by simpa only [ls] using h.left.right
  have hc : Fits final labels out right.size #[Cursor.enter (.alternate l r) ctx] := by
    simpa only [rs, ls, Array.size_append, Nat.add_assoc] using h.right
  exact ⟨h.left.left.rebase (fun i hi => (get_pushPrefix (by omega)).trans (get_prefix (by omega))),
    hb.rebase (fun i hi => get_pushPrefix (by omega)), pick hc lastNode⟩

private theorem last_cursor (ctx : Context) (e : Expr) :
    (cursorOrder ctx e).back? = some (enter e ctx) := by
  induction e generalizing ctx <;> simp [cursorOrder, enter, Array.back?_append, *]

private theorem Compiled.entry_cursor {final base : NFA} {table : Array Cursor} {next : Nat}
    {ctx : Context} {e : Expr} (h : Compiled final table base next ctx e) :
    table[(base.pushRegex next e).start]? = some (enter e ctx) := by
  have len := size_labels base next ctx e
  have lt := NFA.pushRegex_size_lt (nfa := base) (next := next) (e := e)
  have hs : (base.pushRegex next e).start = base.size + ((cursorOrder ctx e).size - 1) := by
    rw [NFA.start, len]
    omega
  have hp : (cursorOrder ctx e).size - 1 < (cursorOrder ctx e).size := by omega
  rw [hs, (h _ hp).2, ← Array.back?_eq_getElem?, last_cursor]

private def GoodOn (final : NFA) (table : Array Cursor) (base : Nat) (cs : Array Cursor) : Prop :=
  ∀ i, i < cs.size → final.nodes[base + i]?.bind (decode table) = cs[i]?.map step

private theorem GoodOn.append {final : NFA} {table l r : Array Cursor} {base : Nat}
    (hl : GoodOn final table base l) (hr : GoodOn final table (base + l.size) r) :
    GoodOn final table base (l ++ r) := by
  intro i hi
  by_cases h : i < l.size
  · simpa only [Array.getElem?_append_left h] using hl i h
  · rw [Array.getElem?_append_right (by omega)]
    have eq : base + l.size + (i - l.size) = base + i := by omega
    simpa only [eq] using hr (i - l.size) (by simp at hi; omega)

private theorem GoodOn.single {final : NFA} {table : Array Cursor} {base : Nat} {c : Cursor} {n : NFA.Node}
    (h : final.nodes[base]? = some n) (hd : decode table n = some (step c)) :
    GoodOn final table base #[c] := by
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  simpa [h] using hd

private theorem atom_good {final base : NFA} {table : Array Cursor} {c : Cursor} {n : NFA.Node}
    (h : Fits final table (base.pushNode n) base.size #[c]) (hd : decode table n = some (step c)) :
    GoodOn final table base.size #[c] :=
  GoodOn.single (pick h lastNode).1 hd

private theorem decode_branch {table : Array Cursor} {body next : Nat} {again exit : Cursor}
    (hb : table[body]? = some again) (hn : table[next]? = some exit) (g : Bool) :
    decode table (branch g body next) = some (ordered g again exit) := by
  cases g <;> simp [branch, ordered, decode, hb, hn]

/-- Local correspondence for every allocated node of a real compiler fragment.
The only continuation premise is the cursor stored at the exit address. -/
private theorem fragment_good {final base : NFA} {table : Array Cursor} {next : Nat}
    {ctx : Context} {e : Expr} (h : Compiled final table base next ctx e)
    (exit : table[next]? = some (resume e ctx)) : GoodOn final table base.size (cursorOrder ctx e) := by
  induction e generalizing base next ctx with
  | empty => exact atom_good h rfl
  | epsilon => exact atom_good h (by simp [decode, exit, step])
  | anchor => exact atom_good h (by simp [decode, exit, step])
  | char => exact atom_good h (by simp [decode, exit, step])
  | classes => exact atom_good h (by simp [decode, exit, step])
  | concat l r il ir =>
    obtain ⟨hl, hr⟩ := h.concat
    have right := ir hl exit
    have left := il hr hl.entry_cursor
    simp only [cursorOrder]
    exact right.append (by simpa only [size_labels base next (.concatRight l :: ctx) r] using left)
  | alternate l r il ir =>
    obtain ⟨hl, hr, hs⟩ := h.alternate
    have left := il hl exit
    have right := ir hr exit
    have join := left.append (by simpa only [size_labels base next (.altLeft r :: ctx) l] using right)
    have hn := hs.1
    simp only [NFA.pushRegex, NFA.pushNode_start] at hn
    have splitGood := GoodOn.single hn (by
      simp [decode, step, hl.entry_cursor, hr.entry_cursor] :
      decode table (.split (base.pushRegex next l).start
        ((base.pushRegex next l).pushRegex next r).start) = some (step (.enter (.alternate l r) ctx)))
    simp only [cursorOrder]
    exact join.append (by
      rw [size_labels (base.pushRegex next l) next (.altRight l :: ctx) r,
        size_labels base next (.altLeft r :: ctx) l] at splitGood
      simpa only [Array.size_append, Nat.add_assoc] using splitGood)
  | group tag body ih =>
    obtain ⟨hc, hb, he⟩ := h.group
    let pre := base.pushNode (.save (2 * tag + 1) next)
    have closeGood := GoodOn.single hc.1 (by simp [step, decode, exit] :
      decode table (.save (2 * tag + 1) next) = some (step (.close tag body ctx)))
    have bodyGood := ih hb (by simpa [pre, resume] using hc.2)
    have bodyAt : table[(pre.pushRegex pre.start body).start]? = some (enter body (.groupBody tag :: ctx)) := hb.entry_cursor
    have join := closeGood.append (by simpa only [pre, NFA.pushNode_size, Array.size_singleton] using bodyGood)
    have hn := he.1
    simp only [NFA.pushRegex, NFA.pushNode_start] at hn
    rw [← show pre.start = base.size from NFA.pushNode_start] at hn
    have openGood := GoodOn.single hn (by simp [step, decode, bodyAt] :
      decode table (.save (2 * tag) (pre.pushRegex pre.start body).start) =
        some (step (.enter (.group tag body) ctx)))
    simp only [cursorOrder]
    exact join.append (by
      rw [size_labels pre pre.start (.groupBody tag :: ctx) body] at openGood
      simpa only [pre, NFA.pushNode_size, Array.size_append, Array.size_singleton, Nat.add_assoc] using openGood)
  | loop req g body ih =>
    let _ : Star := Star.intro' base next req g body
    have hw : Compiled final table baseNfa next ctx (.loop Star.required Star.greedy Star.e') := h
    obtain ⟨he, hb, hc⟩ := hw.loop
    let pre := base.pushNode .fail
    have bodyAt : table[(pre.pushRegex base.size body).start]? =
        some (enter body (.loopBody req g :: ctx)) := hc.entry_cursor
    have backAt : table[base.size]? = some (.back req g body ctx) := hb.2
    have backNode : final.nodes[base.size]? = some (branch g (pre.pushRegex base.size body).start next) := hb.1
    have backGood := GoodOn.single (c := .back req g body ctx) backNode (decode_branch bodyAt exit g)
    have hc' : Compiled final table pre base.size (.loopBody req g :: ctx) body := hc
    have bodyGood := ih hc' (by simpa [resume] using backAt)
    have join := backGood.append (by simpa only [pre, NFA.pushNode_size, Array.size_singleton] using bodyGood)
    have entryNode : final.nodes[(pre.pushRegex base.size body).size]? =
        some (if req then NFA.Node.epsilon (pre.pushRegex base.size body).start
          else if body.mustConsume then .epsilon base.size else branch g (pre.pushRegex base.size body).start next) := by
      have hn := he.1
      rw [Star.start_eq] at hn
      exact hn
    have entryStep : decode table (if req then NFA.Node.epsilon (pre.pushRegex base.size body).start
          else if body.mustConsume then .epsilon base.size else branch g (pre.pushRegex base.size body).start next) =
        some (step (.enter (.loop req g body) ctx)) := by
      by_cases hr : req = true
      · simp [hr, step, decode, bodyAt]
      · by_cases hm : body.mustConsume = true
        · simp [hr, hm, step, decode, backAt]
        · simpa [hr, hm, step] using decode_branch bodyAt exit g
    have entryGood := GoodOn.single entryNode entryStep
    simp only [cursorOrder]
    exact join.append (by
      rw [size_labels pre base.size (.loopBody req g :: ctx) body] at entryGood
      simpa only [pre, NFA.pushNode_size, Array.size_append, Array.size_singleton, Nat.add_assoc] using entryGood)

theorem controlTable_size (e : Expr) : (controlTable e).size = (NFA.compile e).size := by
  rw [NFA.compile, size_labels NFA.done 0 [] e]
  simp [controlTable, NFA.done, NFA.size]

private theorem root_compiled (e : Expr) : Compiled (NFA.compile e) (controlTable e) NFA.done 0 [] e := by
  intro i _
  refine ⟨rfl, ?_⟩
  change ((#[Cursor.accept] ++ cursorOrder [] e)[1 + i]?) = _
  rw [Array.getElem?_append_right (by simp), Array.size_singleton, Nat.add_sub_cancel_left]

theorem entry_correspondence (e : Expr) :
    (controlTable e)[(NFA.compile e).start]? = some (enter e []) :=
  (root_compiled e).entry_cursor

/-- Decode every production instruction by replacing targets with syntax
cursors. It agrees exactly with the cursor step, including the order of forks. -/
theorem step_correspondence (e : Expr) (pc : Nat) (h : pc < (controlTable e).size) :
    (NFA.compile e).nodes[pc]?.bind (decode (controlTable e)) = (controlTable e)[pc]?.map step := by
  have hz : (NFA.compile e).nodes[0]? = some .done := by
    rw [NFA.compile, get_prefix (baseNfa := NFA.done) (show 0 < NFA.done.size by decide)]
    rfl
  have root := fragment_good (root_compiled e) (show (controlTable e)[0]? = some (resume e []) by
    simp [controlTable, resume, Array.getElem?_append_left])
  simpa only [Nat.zero_add, controlTable] using ((GoodOn.single hz (show decode (controlTable e) .done = some (step .accept) from rfl)).append root)
    pc (by simpa [controlTable] using h)

/-- An instruction and its cursor step have the same operation, and each
successor address labels the corresponding successor cursor. -/
inductive DecodedStep (table : Array Cursor) : NFA.Node → Step → Prop where
  | done : DecodedStep table .done .accept
  | fail : DecodedStep table .fail .reject
  | epsilon {i k} : table[i]? = some k → DecodedStep table (.epsilon i) (.epsilon k)
  | anchor {a i k} : table[i]? = some k → DecodedStep table (.anchor a i) (.anchor a k)
  | char {c i k} : table[i]? = some k → DecodedStep table (.char c i) (.char c k)
  | classes {cs i k} : table[i]? = some k → DecodedStep table (.sparse cs i) (.classes cs k)
  | save {slot i k} : table[i]? = some k → DecodedStep table (.save slot i) (.save slot k)
  | fork {i j l r} : table[i]? = some l → table[j]? = some r →
      DecodedStep table (.split i j) (.fork l r)

private theorem DecodedStep.of_decode {table : Array Cursor} {node : NFA.Node} {st : Step}
    (h : decode table node = some st) : DecodedStep table node st := by
  cases node with
  | done | fail => cases h; constructor
  | epsilon i | anchor _ i | char _ i | sparse _ i | save _ i =>
    cases hi : table[i]? with
    | none => simp [decode, hi] at h
    | some k =>
      simp [decode, hi] at h
      subst st
      constructor; exact hi
  | split i j =>
    cases hi : table[i]? <;> cases hj : table[j]? <;> simp [decode, hi, hj] at h
    subst st
    exact .fork hi hj

/-- Expose the compiled instruction at a cursor and its ordered, labelled targets. -/
theorem step_at {e : Expr} {pc : Nat} {cur : Cursor}
    (atPC : (controlTable e)[pc]? = some cur) :
    ∃ node, (NFA.compile e).nodes[pc]? = some node ∧ DecodedStep (controlTable e) node (step cur) := by
  have hs := step_correspondence e pc (Array.getElem?_eq_some_iff.mp atPC).choose
  rw [atPC] at hs
  cases hn : (NFA.compile e).nodes[pc]? with
  | none => simp [hn] at hs
  | some node => exact ⟨node, rfl, .of_decode (by simpa [hn] using hs)⟩

end Regex.Data.Expr.Ordered

end