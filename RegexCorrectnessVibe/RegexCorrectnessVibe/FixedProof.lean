module

import all Regex.NFA.Compile.Basic
public import RegexCorrectnessVibe.FixedCompile

open Regex (NFA)

public section

namespace Regex.Data.Expr.Fixed

open Ordered

private theorem from_push (nfa : NFA) (node : NFA.Node) :
    fromNFA (nfa.pushNode node) = emit (nfa.nodes.map fromNode) (fromNode node) := by
  simp [fromNFA, emit, NFA.pushNode, NFA.start, NFA.size]

/-- Instruction-by-instruction correspondence for the compiler with shared
mandatory repetitions, including its initial jump and ordered loop edge. -/
theorem lower_eq_compile (e : Term) (nfa : NFA) (exit : Nat) :
    lower (nfa.nodes.map fromNode) exit e = fromNFA (pushFixed nfa exit e) := by
  induction e generalizing nfa exit with
  | atom e => exact Ordered.lower_eq_compile e nfa exit
  | group tag e ih =>
    have h := ih (nfa.pushNode (.save (2 * tag + 1) exit)) nfa.size
    simp [NFA.pushNode, NFA.size, fromNFA, fromNode] at h
    simp [lower, pushFixed, emit, NFA.pushNode, NFA.size, fromNFA, fromNode, NFA.start, h]
  | concat l r ihl ihr =>
    simp only [lower, pushFixed, ihr]
    exact ihl _ _
  | alternate l r ihl ihr =>
    simp only [lower, pushFixed, ihl]
    rw [show (fromNFA (pushFixed nfa exit l)).code = (pushFixed nfa exit l).nodes.map fromNode from rfl,
      ihr, from_push]
    rfl
  | loop required greedy e ih =>
    have h := ih (nfa.pushNode .fail) nfa.size
    simp [NFA.pushNode, NFA.size, fromNFA, fromNode] at h
    cases greedy <;> cases required <;>
      simp [lower, pushFixed, emit, choose, splitNode, NFA.pushNode, NFA.size, fromNFA, fromNode,
        NFA.start, h]

theorem graph_eq_compile (e : Term) : graph e = fromNFA (compile e) := by
  simpa only [graph, compile, NFA.done, Array.map_singleton, fromNode] using lower_eq_compile e NFA.done 0

end Regex.Data.Expr.Fixed

end
