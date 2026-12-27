module

import all Regex.Data.Expr
import all Regex.NFA.Compile.Basic
public import RegexCorrectnessVibe.Ordered
public import Regex.NFA.Compile

@[expose]
public section

namespace Regex.Data.Expr.Ordered

open Regex (NFA)

def fromNode : NFA.Node → Control
  | .done => .accept
  | .fail => .reject
  | .epsilon next => .jump next
  | .split l r => .choice l r
  | .anchor a next => .anchor a next
  | .char c next => .char c next
  | .sparse cs next => .classes cs next
  | .save slot next => .write slot next

def fromNFA (nfa : NFA) : Graph := ⟨nfa.nodes.map fromNode, nfa.start⟩

private theorem from_push (nfa : NFA) (node : NFA.Node) :
    fromNFA (nfa.pushNode node) = emit (nfa.nodes.map fromNode) (fromNode node) := by
  simp [fromNFA, emit, NFA.pushNode, NFA.start, NFA.size]

/-- The independently defined control lowering preserves instruction addresses
and branch order in the actual compiler. This is not a search theorem. -/
theorem lower_eq_compile (e : Expr) (nfa : NFA) (exit : Nat) :
    lower (nfa.nodes.map fromNode) exit e = fromNFA (nfa.pushRegex exit e) := by
  induction e generalizing nfa exit with
  | empty | epsilon | anchor | char | classes => simp [lower, NFA.pushRegex, from_push, fromNode]
  | group tag e ih =>
    have h := ih (nfa.pushNode (.save (2 * tag + 1) exit)) nfa.size
    simp [NFA.pushNode, NFA.size, fromNFA, fromNode] at h
    simp [lower, NFA.pushRegex, emit, NFA.pushNode, NFA.size, fromNFA, fromNode, NFA.start, h]
  | concat l r ihl ihr =>
    simp only [lower, NFA.pushRegex, ihr]
    exact ihl _ _
  | alternate l r ihl ihr =>
    simp only [lower, NFA.pushRegex, ihl]
    rw [show (fromNFA (nfa.pushRegex exit l)).code = (nfa.pushRegex exit l).nodes.map fromNode from rfl, ihr, from_push]
    rfl
  | star greedy e ih =>
    have h := ih (nfa.pushNode .fail) nfa.size
    simp [NFA.pushNode, NFA.size, fromNFA, fromNode] at h
    cases greedy <;>
      simp [lower, NFA.pushRegex, emit, choose, NFA.pushNode, NFA.size, fromNFA, fromNode, NFA.start, h]

theorem graph_eq_compile (e : Expr) : graph e = fromNFA (NFA.compile e) :=
  by simpa only [graph, NFA.compile, NFA.done, Array.map_singleton, fromNode] using lower_eq_compile e NFA.done 0

end Regex.Data.Expr.Ordered

end
