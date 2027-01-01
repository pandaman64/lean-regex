module

public import RegexCorrectness.Ordered.Compiler.Compose
public import Regex.NFA.Compile.ProofData.Basic
import all Regex.NFA.Compile.Basic
import all Regex.NFA.Compile.ProofData.Basic
import all Regex.NFA.Basic
import all Regex.Data.Expr.Basic

open Regex NFA.Semantics.Backtracking
open Regex.NFA.Compile.ProofData (Star)

@[expose] public section
namespace Regex.Data.Expr.Ordered.Direct

def interval (lo hi : Nat) : Region := fun j => lo ≤ j ∧ j < hi

/-- The final instruction array agrees with a fragment on just the nodes it added. -/
def Fits (code : Array NFA.Node) (lo : Nat) (part : NFA) : Prop :=
  ∀ j, lo ≤ j → j < part.size → code[j]? = part.nodes[j]?

theorem Fits.bound {code lo part} (h : Fits code lo part) {j : Nat} (hl : lo ≤ j) (hh : j < part.size) :
    j < code.size := by
  have hx := h j hl hh
  rw [getElem?_pos part.nodes j hh] at hx
  by_cases hp : j < code.size
  · exact hp
  ·
    rw [getElem?_neg code j hp] at hx
    cases hx

theorem Fits.clip {code lo hi : _} {part sub : NFA} (h : Fits code lo part)
    (lower : lo ≤ hi) (upper : sub.size ≤ part.size)
    (agree : ∀ j, hi ≤ j → j < sub.size → part.nodes[j]? = sub.nodes[j]?) : Fits code hi sub :=
  fun j a b => (h j (Nat.le_trans lower a) (Nat.lt_of_lt_of_le b upper)).trans (agree j a b)

theorem get_push_prefix (base : NFA) (node : NFA.Node) (j : Nat) (h : j < base.size) :
    (base.pushNode node).nodes[j]? = base.nodes[j]? := by
  rw [getElem?_pos base.nodes j h]
  exact Array.getElem?_push_lt h

theorem get_regex_prefix (base : NFA) (next : Nat) (e : Expr) (j : Nat) (h : j < base.size) :
    (base.pushRegex next e).nodes[j]? = base.nodes[j]? := by
  have h' := Nat.lt_trans h (NFA.pushRegex_size_lt (next := next) (e := e))
  rw [getElem?_pos (base.pushRegex next e).nodes j h', getElem?_pos base.nodes j h]
  exact congrArg some (NFA.pushRegex_get_lt _ h)

theorem get_push_new (base : NFA) (node : NFA.Node) :
    (base.pushNode node).nodes[base.size]? = some node := by
  rw [getElem?_pos (base.pushNode node).nodes _ (show base.size < (base.pushNode node).size by simp)]
  exact congrArg some NFA.pushNode_get_eq

theorem start_ge {base : NFA} {next : Nat} {e : Expr} : base.size ≤ (base.pushRegex next e).start := by
  have h := NFA.pushRegex_size_lt (nfa := base) (next := next) (e := e)
  change base.size ≤ (base.pushRegex next e).size - 1
  omega

theorem start_lt {base : NFA} {next : Nat} {e : Expr} : (base.pushRegex next e).start < (base.pushRegex next e).size := by
  have h := NFA.pushRegex_size_lt (nfa := base) (next := next) (e := e)
  change (base.pushRegex next e).size - 1 < (base.pushRegex next e).size
  omega

open Regex.NFA.Compile.ProofData in
open Regex.NFA.Compile.ProofData.Star in
/-- Resolve the semantic premises for loop entry and backedge against the actual compiler.
The body interval starts after the placeholder, so patching cannot change its nodes. -/
theorem loopLayout (base : NFA) (next : Nat) (req g : Bool) (e : Expr) :
    let _ := Star.intro' base next req g e
    nfa'.nodes[nfa'.start]? = some entry ∧
    nfa'.nodes[base.size]? = some split ∧
    (∀ i, nfaPlaceholder.size ≤ i → i < nfaExpr.size → nfa'.nodes[i]? = nfaExpr.nodes[i]?) := by
  let _ := Star.intro' base next req g e
  change nfa'.nodes[nfa'.start]? = some entry ∧ nfa'.nodes[base.size]? = some split ∧ _
  have sz := Star.size_eq_nfaExpr_plus_one
  have expr := Star.nfaExpr_property
  have ph : base.size < nfaPlaceholder.size := Star.nfaPlaceholder_property
  refine ⟨?_,?_,?_⟩
  · have hb : nfa'.start < nfa'.size := by rw [Star.start_eq,sz]; omega
    rw [getElem?_pos nfa'.nodes _ hb]
    exact congrArg some Star.get_start
  · have hb : base.size < nfa'.size := by omega
    rw [getElem?_pos nfa'.nodes _ hb]
    have hstart : nfaPlaceholder.start = base.size := NFA.pushNode_start
    have hh := Star.get_placeholder_start
    simp only [hstart] at hh
    exact congrArg some hh
  · intro i lo hi
    have hb : i < nfa'.size := by omega
    rw [getElem?_pos nfa'.nodes _ hb,getElem?_pos nfaExpr.nodes _ hi]
    have ph' : nfa.size < nfaPlaceholder.size := Star.nfaPlaceholder_property
    change some nfa'[i] = some nfaExpr[i]
    exact congrArg some (by simpa [show ¬i < nfa.size by omega,show i ≠ nfa.size by omega,hi] using Star.get i hb)

end Regex.Data.Expr.Ordered.Direct
