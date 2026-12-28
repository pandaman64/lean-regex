module

public import RegexCorrectnessVibe.ExprTree.Basic
import all RegexCorrectnessVibe.ExprTree.Basic
public import Regex.NFA.Compile.Lemmas
import all Regex.NFA.Compile.Basic

open Regex (NFA)

public section

namespace Regex.Data.Expr.Ordered

abbrev Fragment := Array (Key × NFA.Node)

private def entry (addr : Address) (node : NFA.Node) : Fragment :=
  #[(⟨addr, .entry⟩, node)]

private def start (base : Nat) (code : Fragment) : Nat := base + code.size - 1

/-- Compiler-side layout of syntax action keys and instructions. The Expr
interpreter does not use this table. `base` is the first available address
and `next` is the target of a successful exit from this fragment. -/
def layout (base next : Nat) (addr : Address) : Expr → Fragment
  | .empty => entry addr .fail
  | .epsilon => entry addr (.epsilon next)
  | .anchor a => entry addr (.anchor a next)
  | .char c => entry addr (.char c next)
  | .classes cs => entry addr (.sparse cs next)
  | .group tag e =>
    let body := layout (base + 1) base (false :: addr) e
    #[(⟨addr, .close⟩, .save (2 * tag + 1) next)] ++ body ++
      entry addr (.save (2 * tag) (start (base + 1) body))
  | .alternate l r =>
    let left := layout base next (false :: addr) l
    let mid := base + left.size
    let right := layout mid next (true :: addr) r
    left ++ right ++ entry addr (.split (start base left) (start mid right))
  | .concat l r =>
    let right := layout base next (true :: addr) r
    let left := layout (base + right.size) (start base right) (false :: addr) l
    right ++ left
  | .loop required greedy e =>
    let body := layout (base + 1) base (false :: addr) e
    let bodyStart := start (base + 1) body
    let branch := if greedy then NFA.Node.split bodyStart next else .split next bodyStart
    let enter := if required then NFA.Node.epsilon bodyStart
      else if e.mustConsume then .epsilon base else branch
    #[(⟨addr, .backedge⟩, branch)] ++ body ++ entry addr enter

private theorem size_sub_one (base extra : Nat) : base + (1 + extra) - 1 = base + extra := by
  omega

/-- Erasing the syntax labels gives exactly the production compiler's
instructions, including the patched loop backedge in the final array. -/
theorem pushRegex_nodes_eq_layout (nfa : NFA) (next : Nat) (addr : Address) (e : Expr) :
    (nfa.pushRegex next e).nodes = nfa.nodes ++ (layout nfa.size next addr e).map Prod.snd := by
  induction e generalizing nfa next addr with
  | empty | epsilon | anchor | char | classes =>
    simp [-Array.append_singleton, -Array.append_singleton_assoc, layout, entry, NFA.pushRegex, NFA.pushNode, Array.push_eq_append]
  | group tag e ih =>
    simp [-Array.append_singleton, -Array.append_singleton_assoc, layout, entry, start, NFA.pushRegex, NFA.pushNode, NFA.start, NFA.size, ih (addr := false :: addr),
      Array.push_eq_append, Array.append_assoc, Array.map_append, size_sub_one]
  | alternate l r ihl ihr | concat l r ihl ihr =>
    simp [-Array.append_singleton, -Array.append_singleton_assoc, layout, entry, start, NFA.pushRegex, NFA.pushNode, NFA.start, NFA.size, ihl (addr := false :: addr), ihr (addr := true :: addr),
      Array.push_eq_append, Array.append_assoc, Array.map_append] <;> simp only [Nat.add_assoc]
  | loop required greedy e ih =>
    simp [-Array.append_singleton, -Array.append_singleton_assoc, layout, entry, start, NFA.pushRegex, NFA.pushNode, NFA.start, NFA.size, ih (addr := false :: addr),
      Array.push_eq_append, Array.append_assoc, Array.map_append, size_sub_one]

theorem compile_nodes_eq_layout {e : Expr} :
    (NFA.compile e).nodes = #[.done] ++ (layout 1 0 [] e).map Prod.snd :=
  pushRegex_nodes_eq_layout NFA.done 0 [] e

/-- The key at fragment index `i` labels NFA address `i + 1`, since address
zero is the accepting continuation. The equality covers out-of-range lookups. -/
theorem compile_getElem?_eq_layout {e : Expr} (i : Nat) :
    (NFA.compile e).nodes[1 + i]? = ((layout 1 0 [] e)[i]?).map Prod.snd := by
  rw [compile_nodes_eq_layout, Array.getElem?_append_right (by simp)]
  simp

/-- The layout contains precisely the Expr evaluator's keys, in compiler order
rather than syntax order. No run of either interpreter is used here. -/
theorem layout_keys_perm (base next : Nat) (addr : Address) (e : Expr) :
    (((layout base next addr e).map Prod.fst).toList).Perm (keys addr e) := by
  induction e generalizing base next addr with
  | empty | epsilon | anchor | char | classes => simp [layout, entry, keys]
  | group tag e ih =>
    simp only [Array.toList_map] at ih
    simp [layout, entry, keys]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ (.cons _ (ih _ _ _)))
  | alternate l r ihl ihr =>
    simp only [Array.toList_map] at ihl ihr
    simp [layout, entry, keys]
    rw [← List.append_assoc]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ ((ihl _ _ _).append (ihr _ _ _)))
  | concat l r ihl ihr =>
    simp only [Array.toList_map] at ihl ihr
    simp [layout, keys]
    exact List.perm_append_comm.trans ((ihl _ _ _).append (ihr _ _ _))
  | loop required greedy e ih =>
    simp only [Array.toList_map] at ih
    simp [layout, entry, keys]
    exact (List.perm_append_comm (l₂ := [_])).trans (.cons _ (.cons _ (ih _ _ _)))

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
theorem keys_nodup (addr : Address) (e : Expr) : (keys addr e).Nodup := by
  induction e generalizing addr with
  | empty | epsilon | anchor | char | classes => simp [keys]
  | concat l r ihl ihr => exact nodup_children (ihl _) (ihr _)
  | alternate l r ihl ihr =>
    refine List.nodup_cons.mpr ⟨?_, nodup_children (ihl _) (ihr _)⟩
    simp [List.mem_append, not_mem_child]
  | group tag body ih | loop tag greedy body ih =>
    simp [keys, List.nodup_cons, not_mem_child, ih]

/-- Distinct instruction addresses in a compiled fragment cannot be given
the same syntax key. This is needed to transport the revisit check. -/
theorem layout_key_injective {base next : Nat} {addr : Address} {e : Expr} {i j : Nat}
    (hi : i < (layout base next addr e).size) (hj : j < (layout base next addr e).size)
    (eq : (layout base next addr e)[i].1 = (layout base next addr e)[j].1) : i = j := by
  have nodup := (layout_keys_perm base next addr e).nodup_iff.mpr (keys_nodup addr e)
  exact (nodup.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp
    (by simpa using eq)

/-- Concatenation schedules its left child first without allocating a key. -/
def firstKey (addr : Address) : Expr → Key
  | .concat l _ => firstKey (false :: addr) l
  | _ => ⟨addr, .entry⟩

private theorem enter_head_key (addr : Address) (e : Expr) (k : Continuation) :
    (enter addr e k).head?.map Prod.fst = some (firstKey addr e) := by
  induction e generalizing addr k <;> simp [enter, firstKey, *]

/-- The last instruction of a fragment is labeled by the first syntax action. -/
theorem layout_last_key (base next : Nat) (addr : Address) (e : Expr) :
    ((layout base next addr e).map Prod.fst).back? = some (firstKey addr e) := by
  induction e generalizing base next addr <;>
    simp [layout, entry, firstKey, Array.map_append, Array.back?_append, *]

private theorem layout_last_eq_enter_head (base next : Nat) (addr : Address) (e : Expr)
    (k : Continuation) :
    ((layout base next addr e).map Prod.fst).back? = (enter addr e k).head?.map Prod.fst :=
  (layout_last_key base next addr e).trans (enter_head_key addr e k).symm

/-- The layout for a closed expression also labels address zero. -/
def compiledLayout (e : Expr) : Fragment :=
  #[(⟨[], .accept⟩, .done)] ++ layout 1 0 [] e

theorem compiledLayout_nodes (e : Expr) : (compiledLayout e).map Prod.snd = (NFA.compile e).nodes := by
  simp [compiledLayout, compile_nodes_eq_layout]

theorem compiledLayout_keys (e : Expr) :
    ((compiledLayout e).map Prod.fst).toList.Perm (⟨[], .accept⟩ :: keys [] e) := by
  simpa [compiledLayout] using (layout_keys_perm 1 0 [] e).cons (⟨[], .accept⟩ : Key)

private theorem keys_no_accept {addr : Address} {e : Expr} {k : Key} (h : k ∈ keys addr e) :
    k.phase ≠ .accept := by
  induction e generalizing addr <;> simp [keys] at h
  all_goals grind

theorem compiledLayout_keys_nodup (e : Expr) : ((compiledLayout e).map Prod.fst).toList.Nodup := by
  apply (compiledLayout_keys e).nodup_iff.mpr
  refine List.nodup_cons.mpr ⟨?_, keys_nodup [] e⟩
  exact fun h => keys_no_accept h rfl

theorem compiledLayout_start_key (e : Expr) :
    (((compiledLayout e).map Prod.fst)[(NFA.compile e).start]?) = some (firstKey [] e) := by
  have hs : (NFA.compile e).size = ((compiledLayout e).map Prod.fst).size := by
    rw [NFA.size, ← compiledLayout_nodes]
    simp
  rw [NFA.start, hs, ← Array.back?_eq_getElem?]
  simp only [compiledLayout, Array.map_append, Array.back?_append, layout_last_key]
  rfl

end Regex.Data.Expr.Ordered

end
