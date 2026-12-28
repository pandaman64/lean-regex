module

public import Regex.Data.Expr
public import Regex.NFA.Basic

open Regex.Data (Expr)

public section

namespace Regex.NFA

def pushNode (nfa : NFA) (node : Node) : NFA :=
  ⟨nfa.nodes.push node⟩

@[simp, grind =]
theorem pushNode_size {nfa : NFA} {node : Node} :
  (nfa.pushNode node).size = nfa.size + 1 := by
  simp [pushNode, size]

@[grind =]
theorem pushNode_get_lt {nfa : NFA} {node : Node}
  (i : Nat) (h : i < nfa.size) :
  (nfa.pushNode node)[i]'(Nat.lt_trans h (by simp only [pushNode_size, Nat.lt_add_one])) = nfa[i] := by
  simp only [pushNode, get_eq_nodes_get]
  grind

@[simp, grind =]
theorem pushNode_get_eq {nfa : NFA} {node : Node} :
  (nfa.pushNode node)[nfa.size] = node := by
  simp [pushNode, ↓get_eq_nodes_get, size]

@[grind =]
theorem pushNode_get {nfa : NFA} {node : Node}
  (i : Nat) (h : i < (nfa.pushNode node).size) :
  (nfa.pushNode node)[i]'h = if h' : i < nfa.size then nfa[i]'h' else node := by
  simp at h
  cases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ h) with
  | inl lt => simp [lt, pushNode_get_lt _ lt]
  | inr eq => simp [eq]

@[simp, grind =]
theorem pushNode_start {nfa : NFA} {node : Node} :
  (nfa.pushNode node).start = nfa.size := by
  grind

@[grind! .]
theorem pushNode_wf {nfa : NFA} {node : Node} (wf : nfa.WellFormed) (inBounds : node.inBounds (nfa.size + 1)) :
  (nfa.pushNode node).WellFormed := by
  refine WellFormed.iff.mpr ⟨by grind, ?_⟩
  simp only [pushNode_size, pushNode_get]
  intro i h
  split
  next h => exact Node.inBounds_of_inBounds_of_le (wf.inBounds i h) (Nat.le_succ _)
  next => exact inBounds

/--
  Compile a Regex and append the resulting nodes to the NFA. The nodes will transition to `next` on match.
-/
@[grind =, expose]
def pushRegex (nfa : NFA) (next : Nat) : Expr → NFA
  | .empty => nfa.pushNode .fail
  | .epsilon => nfa.pushNode (.epsilon next)
  | .anchor a => nfa.pushNode (.anchor a next)
  | .char c => nfa.pushNode (.char c next)
  | .classes cs => nfa.pushNode (.sparse cs next)
  | .group index e =>
    -- push the closing save node first
    let nfa' := nfa.pushNode (.save (2 * index + 1) next)
    let nfa'' := nfa'.pushRegex nfa'.start e
    nfa''.pushNode (.save (2 * index) nfa''.start)
  | .alternate e₁ e₂ =>
    -- TODO: it feels better to compile r₂ first to align with concat
    let nfa₁ := nfa.pushRegex next e₁
    let start₁ := nfa₁.start
    let nfa₂ := nfa₁.pushRegex next e₂
    let start₂ := nfa₂.start

    let split := Node.split start₁ start₂

    nfa₂.pushNode split
  | .concat e₁ e₂ =>
    let nfa₂ := nfa.pushRegex next e₂
    nfa₂.pushRegex nfa₂.start e₁
  | .loop required greedy e =>
    -- If the body may match empty, compile e* as (?:e+)? so the initial
    -- branch is distinct from the loop branch (rust-lang/regex#779).
    let patchAt := nfa.size
    -- We need to generate a placeholder node first. We use `fail` for it because
    -- 1. We want to make sure `done` does not appear except at the first node.
    -- 2. variants without data are represented as a boxed integer so there is one less allocation.
    let placeholder := nfa.pushNode .fail
    let compiled := placeholder.pushRegex patchAt e
    let split := if greedy then .split compiled.start next else .split next compiled.start
    -- Keep the entry last. `+` enters the body directly; `*` with a
    -- consuming body jumps to the sole split, as in rust/regex. Duplicating
    -- that split can change priority when this loop is inside another one.
    let quest := compiled.pushNode (if required then .epsilon compiled.start
      else if e.mustConsume then .epsilon patchAt else split)

    -- While we know that `pushRegex` increase the size and hence this `setIfInBounds` is always
    -- in bounds, we don't use that information to eliminate the bounds check. This is because
    -- it requires changing the return type to `{ nfa' : NFA // nfa.size < nfa'.size }`
    -- which is much more inconvenient to work with.
    let patched := ⟨quest.nodes.setIfInBounds patchAt split⟩
    patched

def compile (r : Expr) : NFA := done.pushRegex 0 r

end NFA

end Regex

end
