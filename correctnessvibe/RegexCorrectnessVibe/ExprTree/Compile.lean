module

public import RegexCorrectnessVibe.ExprTree.Basic
import all RegexCorrectnessVibe.ExprTree.Basic
import all Regex.Data.Expr.Basic
import all Regex.NFA.Compile.ProofData.Basic
import all Regex.NFA.Compile.Basic

open Regex.NFA.Compile.ProofData
open Regex.NFA.Compile.ProofData (nfa')
open Regex.NFA.Compile.ProofData renaming nfa → baseNfa

namespace Regex.Data.Expr.Ordered

/-- Only the assignment of syntax keys to addresses. No NFA instruction is emitted. -/
private def labelOrder (addr : Address) : Expr → Array Key
  | .concat l r => labelOrder (true :: addr) r ++ labelOrder (false :: addr) l
  | .alternate l r => labelOrder (false :: addr) l ++ labelOrder (true :: addr) r ++ #[⟨addr, .entry⟩]
  | .group _ body => #[⟨addr, .close⟩] ++ labelOrder (false :: addr) body ++ #[⟨addr, .entry⟩]
  | .loop _ _ body => #[⟨addr, .backedge⟩] ++ labelOrder (false :: addr) body ++ #[⟨addr, .entry⟩]
  | _ => #[⟨addr, .entry⟩]

private theorem size_labels (base : NFA) (next : Nat) (addr : Address) (e : Expr) :
    (base.pushRegex next e).size = base.size + (labelOrder addr e).size := by
  induction e generalizing base next addr with
  | empty | epsilon | anchor | char | classes => simp [NFA.pushRegex, labelOrder]
  | group tag body ih =>
    simp [NFA.pushRegex, labelOrder, ih (addr := false :: addr), Nat.add_assoc]
  | alternate l r ihl ihr | concat l r ihl ihr =>
    simp [NFA.pushRegex, labelOrder, ihl (addr := false :: addr), ihr (addr := true :: addr), Nat.add_assoc]
  | loop required greedy body ih =>
    let _ : Star := Star.intro' base next required greedy body
    change nfa'.size = base.size + (labelOrder addr (.loop required greedy body)).size
    rw [Star.size_eq_nfaExpr_plus_one]
    change ((base.pushNode .fail).pushRegex base.size body).size + 1 = _
    simp [labelOrder, ih (addr := false :: addr), Nat.add_assoc]

/-- Over the same address interval, the final machine retains the actual
compiled instructions and the corresponding syntax labels. -/
private def Fits (final : NFA) (labels : Array Key) (part : NFA) (lo : Nat)
    (ks : Array Key) : Prop :=
  ∀ i, i < ks.size → final.nodes[lo + i]? = part.nodes[lo + i]? ∧ labels[lo + i]? = ks[i]?

private theorem Fits.left {final part : NFA} {labels l r : Array Key} {lo : Nat}
    (h : Fits final labels part lo (l ++ r)) : Fits final labels part lo l := by
  intro i hi
  simpa only [Array.getElem?_append_left hi] using h i (by simp; omega)

private theorem Fits.right {final part : NFA} {labels l r : Array Key} {lo : Nat}
    (h : Fits final labels part lo (l ++ r)) : Fits final labels part (lo + l.size) r := by
  intro i hi
  have hh := h (l.size + i) (by simp; omega)
  rw [Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at hh
  exact hh

private theorem Fits.rebase {final part sub : NFA} {labels ks : Array Key} {lo : Nat}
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

private theorem Fits.single {final part : NFA} {labels : Array Key} {key : Key} {lo : Nat}
    (h : Fits final labels part lo #[key]) :
    final.nodes[lo]? = part.nodes[lo]? ∧ labels[lo]? = some key := by
  simpa using h 0 (by simp)

private def Compiled (final : NFA) (labels : Array Key) (base : NFA) (next : Nat)
    (addr : Address) (e : Expr) : Prop :=
  Fits final labels (base.pushRegex next e) base.size (labelOrder addr e)

private theorem Compiled.concat {final base : NFA} {labels : Array Key} {next : Nat}
    {addr : Address} {l r : Expr} (h : Compiled final labels base next addr (.concat l r)) :
    Compiled final labels base next (true :: addr) r ∧
      Compiled final labels (base.pushRegex next r) (base.pushRegex next r).start (false :: addr) l := by
  let nr := base.pushRegex next r
  change Fits final labels (nr.pushRegex nr.start l) base.size
    (labelOrder (true :: addr) r ++ labelOrder (false :: addr) l) at h
  refine ⟨h.left.rebase (fun i hi => get_prefix (by rw [size_labels (addr := true :: addr)]; omega)), ?_⟩
  simpa only [Compiled, size_labels base next (true :: addr) r] using h.right

private def LabelAt (final : NFA) (labels : Array Key) (pc : Nat) (k : Key) (node : NFA.Node) : Prop :=
  final.nodes[pc]? = some node ∧ labels[pc]? = some k

private theorem pick {final part : NFA} {labels : Array Key} {key : Key} {pc : Nat} {node : NFA.Node}
    (h : Fits final labels part pc #[key]) (hn : part.nodes[pc]? = some node) :
    LabelAt final labels pc key node := ⟨h.single.1.trans hn, h.single.2⟩

private theorem lastNode {baseNfa : NFA} {node : NFA.Node} :
    (baseNfa.pushNode node).nodes[baseNfa.size]? = some node := by simp [NFA.pushNode, NFA.size]

private theorem labelAtom {final base : NFA} {labels : Array Key} {addr : Address} {node : NFA.Node}
    (h : Fits final labels (base.pushNode node) base.size #[⟨addr, .entry⟩]) :
    LabelAt final labels (base.pushNode node).start ⟨addr, .entry⟩ node := by
  rw [NFA.pushNode_start]
  exact pick h lastNode

private def branch (greedy : Bool) (body next : Nat) : NFA.Node :=
  if greedy then .split body next else .split next body

private theorem Compiled.loop [Star] {final : NFA} {labels : Array Key} {addr : Address}
    (h : Compiled final labels baseNfa next addr (.loop Star.required Star.greedy Star.e')) :
    LabelAt final labels nfa'.start ⟨addr, .entry⟩ Star.entry ∧
    LabelAt final labels baseNfa.size ⟨addr, .backedge⟩ Star.split ∧
    Compiled final labels Star.nfaPlaceholder baseNfa.size (false :: addr) Star.e' := by
  unfold Compiled at h
  rw [← Star.eq', labelOrder] at h
  have hs := size_labels Star.nfaPlaceholder baseNfa.size (false :: addr) Star.e'
  change Star.nfaExpr.size = _ at hs
  have heq : baseNfa.size + (#[(⟨addr, Phase.backedge⟩ : Key)] ++ labelOrder (false :: addr) Star.e').size = nfa'.start := by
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
  have bodyFit : Fits final labels nfa' Star.nfaPlaceholder.size (labelOrder (false :: addr) Star.e') := by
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

private theorem Compiled.group {final base : NFA} {labels : Array Key} {next tag : Nat}
    {addr : Address} {e : Expr} (h : Compiled final labels base next addr (.group tag e)) :
    let pre := base.pushNode (.save (2 * tag + 1) next)
    let inner := pre.pushRegex pre.start e
    LabelAt final labels base.size ⟨addr, .close⟩ (.save (2 * tag + 1) next) ∧
    Compiled final labels pre pre.start (false :: addr) e ∧
    LabelAt final labels (base.pushRegex next (.group tag e)).start ⟨addr, .entry⟩
      (.save (2 * tag) inner.start) := by
  let pre := base.pushNode (.save (2 * tag + 1) next)
  let inner := pre.pushRegex pre.start e
  let out := inner.pushNode (.save (2 * tag) inner.start)
  have ps : pre.size = base.size + 1 := NFA.pushNode_size
  change Fits final labels out base.size (#[⟨addr, .close⟩] ++ labelOrder (false :: addr) e ++ #[⟨addr, .entry⟩]) at h
  change _ ∧ _ ∧ LabelAt final labels out.start _ _
  rw [show out.start = inner.size from NFA.pushNode_start]
  have hs : inner.size = base.size + (#[(⟨addr, Phase.close⟩ : Key)] ++ labelOrder (false :: addr) e).size := by
    dsimp [inner]; rw [size_labels (addr := false :: addr), ps]; simp [Nat.add_assoc]
  have hclose := h.left.left.rebase (sub := pre) fun i hi =>
    (get_pushPrefix (baseNfa := inner) (i := base.size + i) (by have := NFA.pushRegex_size_lt (nfa := pre) (next := pre.start) (e := e); change pre.size < inner.size at this; simp at hi; omega)).trans
    (get_prefix (baseNfa := pre) (by simp at hi; omega))
  have hbody : Fits final labels out pre.size (labelOrder (false :: addr) e) := by
    simpa [ps] using h.left.right
  exact ⟨pick hclose lastNode, hbody.rebase (fun i hi => get_pushPrefix (by rw [hs]; simp; omega)),
    pick (hs.symm ▸ h.right) lastNode⟩

private theorem Compiled.alternate {final base : NFA} {labels : Array Key} {next : Nat}
    {addr : Address} {l r : Expr} (h : Compiled final labels base next addr (.alternate l r)) :
    let left := base.pushRegex next l
    let right := left.pushRegex next r
    Compiled final labels base next (false :: addr) l ∧
    Compiled final labels left next (true :: addr) r ∧
    LabelAt final labels (base.pushRegex next (.alternate l r)).start ⟨addr, .entry⟩ (.split left.start right.start) := by
  let left := base.pushRegex next l
  let right := left.pushRegex next r
  let out := right.pushNode (.split left.start right.start)
  have ls : left.size = base.size + (labelOrder (false :: addr) l).size := size_labels ..
  have rs : right.size = left.size + (labelOrder (true :: addr) r).size := size_labels ..
  change Fits final labels out base.size (labelOrder (false :: addr) l ++ labelOrder (true :: addr) r ++ #[⟨addr, .entry⟩]) at h
  change _ ∧ _ ∧ LabelAt final labels out.start _ _
  rw [show out.start = right.size from NFA.pushNode_start]
  have hb : Fits final labels out left.size (labelOrder (true :: addr) r) := by simpa only [ls] using h.left.right
  have hc : Fits final labels out right.size #[⟨addr, .entry⟩] := by
    simpa only [rs, ls, Array.size_append, Nat.add_assoc] using h.right
  exact ⟨h.left.left.rebase (fun i hi => (get_pushPrefix (by omega)).trans (get_prefix (by omega))),
    hb.rebase (fun i hi => get_pushPrefix (by omega)), pick hc lastNode⟩

private theorem address_parent {addr : Address} {k : Key} {b : Bool}
    (h : ∃ path, k.address = path ++ b :: addr) : ∃ path, k.address = path ++ addr := by
  obtain ⟨path, eq⟩ := h
  exact ⟨path ++ [b], by simpa using eq⟩

private theorem key_address {addr : Address} {e : Expr} {k : Key} (h : k ∈ keys addr e) :
    ∃ path, k.address = path ++ addr := by
  induction e generalizing addr with
  | empty | epsilon | anchor | char | classes =>
    simp [keys] at h
    subst k
    exact ⟨[], rfl⟩
  | concat l r ihl ihr =>
    rcases List.mem_append.mp h with h | h
    · exact address_parent (ihl h)
    · exact address_parent (ihr h)
  | alternate l r ihl ihr =>
    simp only [keys, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨[], rfl⟩
    · exact address_parent (ihl h)
    · exact address_parent (ihr h)
  | group tag body ih | loop tag greedy body ih =>
    simp only [keys, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
    · exact address_parent (ih h)

private theorem not_mem_child {addr : Address} {b : Bool} {p : Phase} {e : Expr} :
    (⟨addr, p⟩ : Key) ∉ keys (b :: addr) e := by
  intro h
  obtain ⟨path, eq⟩ := key_address h
  have len := congrArg List.length eq
  simp at len
  omega

private theorem nodup_children {addr : Address} {l r : Expr}
    (hl : (keys (false :: addr) l).Nodup) (hr : (keys (true :: addr) r).Nodup) :
    (keys (false :: addr) l ++ keys (true :: addr) r).Nodup := by
  refine List.nodup_append.mpr ⟨hl, hr, ?_⟩
  intro k hk j hj eq
  subst j
  obtain ⟨left, heql⟩ := key_address hk
  obtain ⟨right, heqr⟩ := key_address hj
  have eq : (left ++ [false]) ++ addr = (right ++ [true]) ++ addr := by
    simpa using heql.symm.trans heqr
  have last := congrArg List.getLast? (List.append_cancel_right eq)
  simp [List.getLast?_append] at last

/-- Each syntax action occurs exactly once in the initial key inventory. -/
private theorem syntax_keys_nodup (addr : Address) (e : Expr) : (keys addr e).Nodup := by
  induction e generalizing addr with
  | empty | epsilon | anchor | char | classes => simp [keys]
  | concat l r ihl ihr => exact nodup_children (ihl _) (ihr _)
  | alternate l r ihl ihr =>
    refine List.nodup_cons.mpr ⟨?_, nodup_children (ihl _) (ihr _)⟩
    simp [List.mem_append, not_mem_child]
  | group tag body ih | loop tag greedy body ih =>
    simp [keys, List.nodup_cons, not_mem_child, ih]

private theorem keys_no_accept {addr : Address} {e : Expr} {k : Key} (h : k ∈ keys addr e) :
    k.phase ≠ .accept := by
  induction e generalizing addr <;> simp [keys] at h
  all_goals grind

private theorem order_perm (addr : Address) (e : Expr) :
    (labelOrder addr e).toList.Perm (keys addr e) := by
  induction e generalizing addr with
  | empty | epsilon | anchor | char | classes => simp [labelOrder, keys]
  | group tag e ih =>
    simp [labelOrder, keys]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ (.cons _ (ih _)))
  | alternate l r ihl ihr =>
    simp [labelOrder, keys]
    rw [← List.append_assoc]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ ((ihl _).append (ihr _)))
  | concat l r ihl ihr =>
    simp [labelOrder, keys]
    exact List.perm_append_comm.trans ((ihl _).append (ihr _))
  | loop required greedy e ih =>
    simp [labelOrder, keys]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ (.cons _ (ih _)))

/-- Syntax keys in production instruction order, including the accepting instruction. -/
private def compiledLabels (e : Expr) : Array Key := #[⟨[], .accept⟩] ++ labelOrder [] e

private theorem labels_perm (e : Expr) : (compiledLabels e).toList.Perm (⟨[], .accept⟩ :: keys [] e) := by
  simpa [compiledLabels] using (order_perm [] e).cons (⟨[], .accept⟩ : Key)

private theorem compiled_root (e : Expr) : Compiled (NFA.compile e) (compiledLabels e) NFA.done 0 [] e := by
  intro i _
  refine ⟨rfl, ?_⟩
  change ((#[(⟨[], .accept⟩ : Key)]) ++ labelOrder [] e)[1 + i]? = _
  rw [Array.getElem?_append_right (by simp), Array.size_singleton, Nat.add_sub_cancel_left]

-- The two split instructions have distinct keys; they enter the same body.
example :
    let e := Expr.loop false true .epsilon
    let labels := compiledLabels e
    let nodes := (Regex.NFA.compile e).nodes
    labels.size = nodes.size ∧ labels.toList.zip nodes.toList =
      [(⟨[], .accept⟩, .done), (⟨[], .backedge⟩, .split 2 0),
        (⟨[false], .entry⟩, .epsilon 1), (⟨[], .entry⟩, .split 2 0)] := by
  constructor
  · rfl
  · have h : Expr.epsilon.mustConsume = false := rfl
    simp [compiledLabels, labelOrder, NFA.compile, NFA.done, NFA.pushRegex, NFA.pushNode, NFA.start, NFA.size, h]

end Regex.Data.Expr.Ordered
