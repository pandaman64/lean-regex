module

import all Regex.Syntax.Parser.Basic
import all Regex.NFA.Compile.Basic
public import RegexCorrectnessVibe.OrderedCompile
public import RegexCorrectnessVibe.AnchoredVM
public import Regex.Syntax.Parser

open Regex (NFA)
open Regex.Syntax.Parser (Ast ToRegexState ParseOption Error)
open String (Pos)

@[expose]
public section

namespace Regex.Data.Expr.Fixed

/-- Experimental compiler input. `loop true` is one-or-more with a shared
body, not a concatenation of separate mandatory and optional copies. -/
inductive Term where
  | atom (e : Expr)
  | group (tag : Nat) (e : Term)
  | alternate (l r : Term)
  | concat (l r : Term)
  | loop (required greedy : Bool) (e : Term)

def copies (e : Term) : Nat → Term
  | 0 => .atom .epsilon
  | 1 => e
  | n + 2 => .concat (copies e (n + 1)) e

def optional (greedy : Bool) (e : Term) : Term :=
  if greedy then .alternate e (.atom .epsilon) else .alternate (.atom .epsilon) e

/-- Preserve the existing finite-repeat lowering. For unbounded `{n,}` with
`n > 0`, share the last required copy with the loop (as for `+`). -/
def repetitions (min : Nat) (max : Option Nat) (greedy : Bool) (e : Term) : Term :=
  match max with
  | none => match min with
    | 0 => .loop false greedy e
    | 1 => .loop true greedy e
    | n + 2 => .concat (copies e (n + 1)) (.loop true greedy e)
  | some max =>
    if min == 0 then
      copies (optional (if max == 1 then greedy else true) e) max
    else if min == max then copies e min
    else .concat (copies e min) (copies (optional greedy e) (max - min))

def fromAst (state : ToRegexState) : Ast → ToRegexState × Term
  | .group e =>
    let (state', t) := fromAst { state with index := state.index + 1 } e
    ({ state' with caseInsensitive := state.caseInsensitive }, .group state.index t)
  | .alternate l r =>
    let (state', l') := fromAst state l
    let (state'', r') := fromAst state' r
    (state'', .alternate l' r')
  | .concat l r =>
    let (state', l') := fromAst state l
    let (state'', r') := fromAst state' r
    (state'', .concat l' r')
  | .repeat min max greedy e =>
    let (state', t) := fromAst state e
    (state', repetitions min max greedy t)
  | a =>
    let (state', e) := a.toRegexAux state
    (state', .atom e)

/-- Keep quantifier information until compilation; do not infer `+` by
pattern-matching on an existing `Expr.concat`. -/
def parse (pattern : String) (options : ParseOption := {}) : Except Error Term :=
  (Regex.Syntax.Parser.parseAst pattern).map fun ast =>
    (fromAst ⟨0, options.caseInsensitive⟩ (.group ast)).2

def bound : Term → Nat
  | .atom e => Linden.captureBound e
  | .group tag e => max (tag + 1) (bound e)
  | .concat l r | .alternate l r => max (bound l) (bound r)
  | .loop _ _ e => bound e

def splitNode (greedy : Bool) (body exit : Nat) : NFA.Node :=
  if greedy then .split body exit else .split exit body

def pushFixed (nfa : NFA) (exit : Nat) : Term → NFA
  | .atom e => nfa.pushRegex exit e
  | .group tag e =>
    let close := nfa.pushNode (.save (2 * tag + 1) exit)
    let body := pushFixed close close.start e
    body.pushNode (.save (2 * tag) body.start)
  | .alternate l r =>
    let left := pushFixed nfa exit l
    let right := pushFixed left exit r
    right.pushNode (.split left.start right.start)
  | .concat l r =>
    let right := pushFixed nfa exit r
    pushFixed right right.start l
  | .loop required greedy e =>
    let body := pushFixed (nfa.pushNode .fail) nfa.size e
    let branch := splitNode greedy body.start exit
    let patched : NFA := ⟨body.nodes.setIfInBounds nfa.size branch⟩
    -- The public VM expects the entry to be the final NFA node. This jump is
    -- only the initial entry; the back edge leads to the body, not the jump.
    patched.pushNode (if required then .epsilon body.start else branch)

def compile (e : Term) : NFA := pushFixed NFA.done 0 e

open Ordered in
def lower (code : Array Control) (exit : Nat) : Term → Graph
  | .atom e => Ordered.lower code exit e
  | .group tag e =>
    let close := emit code (.write (2 * tag + 1) exit)
    let body := lower close.code close.entry e
    emit body.code (.write (2 * tag) body.entry)
  | .alternate l r =>
    let left := lower code exit l
    let right := lower left.code exit r
    emit right.code (.choice left.entry right.entry)
  | .concat l r =>
    let right := lower code exit r
    lower right.code right.entry l
  | .loop required greedy e =>
    let loop := emit code .reject
    let body := lower loop.code loop.entry e
    let branch := choose greedy body.entry exit
    emit (body.code.setIfInBounds loop.entry branch) (if required then .jump body.entry else branch)

def graph (e : Term) : Ordered.Graph := lower #[.accept] 0 e

/-- The exact ordered tree used by `observe`, before choosing a leaf. -/
def searchTree {s : String} (e : Term) (p : Pos s) : Linden.Tree (Pos s × Ordered.Slots s) :=
  let program := graph e
  Ordered.explore program.code ((Linden.remaining p + 1) * (program.code.size + 1))
    program.entry p [] (fun _ => none)

/-- Display the common endpoint-and-slots result in the requested tag order. -/
def observeResult {s : String} (result : Option (Pos s × Ordered.Slots s))
    (tags : List Nat) : Linden.Observation := do
  let (q, slots) ← result
  return (q.offset.byteIdx, tags.map fun tag => do
    let l ← slots (2 * tag)
    let r ← slots (2 * tag + 1)
    return (l.offset.byteIdx, r.offset.byteIdx))

/-- Unlike `observeVM`, this evaluates the ordered reference tree. -/
def observe {s : String} (e : Term) (p : Pos s) (tags : List Nat) : Linden.Observation :=
  observeResult (searchTree e p).first tags

private theorem size_pushFixed (e : Term) (nfa : NFA) (exit : Nat) :
    nfa.size < (pushFixed nfa exit e).size := by
  induction e generalizing nfa exit <;> simp only [pushFixed, NFA.pushNode_size]
  case atom => exact NFA.pushRegex_size_lt
  case group tag e ih => have h := ih (nfa.pushNode (.save (2 * tag + 1) exit)) (nfa.pushNode (.save (2 * tag + 1) exit)).start; grind
  case alternate l r ihl ihr => have h := ihl nfa exit; have h' := ihr (pushFixed nfa exit l) exit; omega
  case concat l r ihl ihr => exact Nat.lt_trans (ihr nfa exit) (ihl _ _)
  case loop required greedy e ih =>
    have h := ih (nfa.pushNode .fail) nfa.size
    simp [NFA.size, NFA.pushNode] at h ⊢
    omega

theorem patch_wf (nfa : NFA) (wf : nfa.WellFormed) (i : Nat) (node : NFA.Node)
    (hn : node.inBounds nfa.size) : (NFA.mk (nfa.nodes.setIfInBounds i node)).WellFormed := by
  have hs : (NFA.mk (nfa.nodes.setIfInBounds i node)).size = nfa.size := by simp [NFA.size]
  refine ⟨by simpa [hs] using wf.size_lt, ?_⟩
  intro j hj
  rw [hs]
  have hj' : j < nfa.size := hs ▸ hj
  rw [NFA.get_eq_nodes_get]
  change ((nfa.nodes.setIfInBounds i node)[j]'(by simpa [NFA.size] using hj')).inBounds nfa.size
  rw [Array.getElem_setIfInBounds hj']
  split
  · exact hn
  · exact wf.inBounds j hj'

theorem pushFixed_wf (e : Term) (nfa : NFA) (exit : Nat)
    (wf : nfa.WellFormed) (he : exit < nfa.size) : (pushFixed nfa exit e).WellFormed := by
  induction e generalizing nfa exit with
  | atom e => exact NFA.pushRegex_wf wf he
  | group tag e ih =>
    let close := nfa.pushNode (.save (2 * tag + 1) exit)
    have hc : close.WellFormed := NFA.pushNode_wf wf (by simp; omega)
    let body := pushFixed close close.start e
    have hb : body.WellFormed := ih close close.start hc hc.start_lt
    exact NFA.pushNode_wf hb (by simp only [NFA.Node.inBounds.save_iff]; exact Nat.lt_succ_of_lt hb.start_lt)
  | concat l r ihl ihr =>
    have hr := ihr nfa exit wf he
    exact ihl _ _ hr hr.start_lt
  | alternate l r ihl ihr =>
    have hl := ihl nfa exit wf he
    have hr := ihr _ _ hl (Nat.lt_trans he (size_pushFixed l nfa exit))
    apply NFA.pushNode_wf hr
    simp only [NFA.Node.inBounds.split_iff]
    exact ⟨Nat.lt_succ_of_lt (Nat.lt_trans hl.start_lt (size_pushFixed r _ _)), Nat.lt_succ_of_lt hr.start_lt⟩
  | loop required greedy e ih =>
    let body := pushFixed (nfa.pushNode .fail) nfa.size e
    have hb : body.WellFormed := ih _ _ (NFA.pushNode_wf wf (by simp)) (by simp)
    have hs : nfa.size < body.size := Nat.lt_trans (by simp) (size_pushFixed e _ _)
    have hbranch : (splitNode greedy body.start exit).inBounds body.size := by
      cases greedy <;> simp [splitNode, hb.start_lt, Nat.lt_trans he hs]
    have hp := patch_wf body hb nfa.size (splitNode greedy body.start exit) hbranch
    apply NFA.pushNode_wf hp
    have hsize : (NFA.mk (body.nodes.setIfInBounds nfa.size (splitNode greedy body.start exit))).size = body.size := by simp [NFA.size]
    rw [hsize]
    cases required
    · exact NFA.Node.inBounds_of_inBounds_of_le hbranch (Nat.le_succ _)
    · exact NFA.Node.inBounds.epsilon_iff.mpr (Nat.lt_succ_of_lt hb.start_lt)

theorem compile_wf (e : Term) : (compile e).WellFormed :=
  pushFixed_wf e NFA.done 0 NFA.done_WellFormed NFA.done_WellFormed.size_lt

def observeVM {s : String} (e : Term) (p : Pos s) (tags : List Nat) : Linden.Observation := do
  let tagBound := bound e
  let nfa := compile (.group tagBound e)
  let hist ← Regex.VM.captureAnchored (Regex.HistoryStrategy s) nfa (compile_wf _) p
  let writes := (show List (Nat × Pos s) from hist).reverse
  let get := fun i => (writes.find? (fun x => x.1 == i)).map (fun x => x.2.offset.byteIdx)
  let q ← get (2 * tagBound + 1)
  return (q, tags.map fun tag => if tag < tagBound then
    (do return (← get (2 * tag), ← get (2 * tag + 1))) else none)

end Regex.Data.Expr.Fixed

end
