module

import all Regex.NFA
import all RegexCorrectness.Strategy.Materialize.Basic
public import RegexCorrectnessVibe.UnanchoredSpec
public import RegexCorrectnessVibe.PikeBridge.Projection
public import RegexCorrectness.Strategy.Materialize.Naturality

open Regex (NFA)
open Regex.Strategy (equivPos materializeRegexGroups materializeUpdates)
open String (Pos PosPlusOne)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

/-! A successful leaf of the ordered interpreter follows a production NFA
path and replays exactly its `save` instructions. The ordering matters only
when choosing which successful branch to trace. -/

private theorem prepend_path {s : String} {nfa : NFA} {i j k : Nat} {p r q : Pos s}
    {update : Option (Nat × Pos s)} {updates : List (Nat × Pos s)}
    (step : nfa.Step 0 i p j r update)
    (rest : (j = k ∧ r = q ∧ updates = []) ∨ nfa.Path 0 j r k q updates) :
    nfa.Path 0 i p k q (List.ofOption update ++ updates) := by
  rcases rest with ⟨rfl, rfl, rfl⟩ | path
  · simpa using NFA.Path.last step
  · cases update <;> exact NFA.Path.more step path

/-- Trace the selected DFS leaf to a `done` node. The trace may be empty
when starting at that node. Capture slots replay the incoming history
followed by every write on the selected path, in execution order. -/
theorem explore_first_path {s : String} {nfa : NFA} {fuel pc : Nat} {p q : Pos s}
    {seen : List Nat} {history : List (Nat × Pos s)} {slots : Slots s}
    (hit : (explore (fromNFA nfa).code fuel pc p seen (historySlots history)).first =
      some (q, slots)) :
    ∃ (k : Nat) (hk : k < nfa.size) (updates : List (Nat × Pos s)),
      nfa[k] = .done ∧
      ((pc = k ∧ p = q ∧ updates = []) ∨ nfa.Path 0 pc p k q updates) ∧
      slots = historySlots (history ++ updates) := by
  induction fuel generalizing pc p seen history with
  | zero => simp [explore, Linden.Tree.first] at hit
  | succ fuel ih =>
    by_cases hv : pc ∈ seen
    · simp [explore, hv, Linden.Tree.first] at hit
    by_cases hp : pc < nfa.size
    · have get : (fromNFA nfa).code[pc]? = some (fromNode nfa[pc]) := by
        have hnodes : pc < nfa.nodes.size := hp
        rw [fromNFA, Array.getElem?_map, getElem?_pos nfa.nodes pc hnodes]
        rfl
      have extend {j : Nat} {r : Pos s} {seen' : List Nat} {update : Option (Nat × Pos s)}
          (step : nfa.Step 0 pc p j r update)
          (next : (explore (fromNFA nfa).code fuel j r seen'
            (historySlots (history ++ List.ofOption update))).first = some (q, slots)) :
          ∃ (k : Nat) (hk : k < nfa.size) (updates : List (Nat × Pos s)),
            nfa[k] = .done ∧
            ((pc = k ∧ p = q ∧ updates = []) ∨ nfa.Path 0 pc p k q updates) ∧
            slots = historySlots (history ++ updates) := by
        obtain ⟨k, hk, updates, done, path, eq⟩ := ih next
        exact ⟨k, hk, _, done, .inr (prepend_path step path), by simpa [List.append_assoc] using eq⟩
      cases node : nfa[pc] with
      | done =>
        simp [explore, hv, get, node, fromNode, Linden.Tree.first] at hit
        exact ⟨pc, hp, [], node, .inl ⟨rfl, hit.1, rfl⟩, by simpa using hit.2.symm⟩
      | fail => simp [explore, hv, get, node, fromNode, Linden.Tree.first] at hit
      | epsilon next =>
        apply extend (.epsilon (Nat.zero_le _) hp node)
        simpa [explore, hv, get, node, fromNode] using hit
      | split l r =>
        simp [explore, hv, get, node, fromNode, Linden.Tree.first] at hit
        cases left : (explore (fromNFA nfa).code fuel l p (pc :: seen) (historySlots history)).first with
        | none =>
          apply extend (.splitRight (Nat.zero_le _) hp node)
          simpa [left] using hit
        | some result =>
          apply extend (seen' := pc :: seen) (.splitLeft (Nat.zero_le _) hp node)
          simp only [List.ofOption, List.append_nil, left]
          simpa [left] using hit
      | anchor a next =>
        by_cases ha : a.test p
        · apply extend (.anchor (Nat.zero_le _) hp node ha)
          simpa [explore, hv, get, node, fromNode, ha] using hit
        · simp [explore, hv, get, node, fromNode, ha, Linden.Tree.first] at hit
      | char c next =>
        by_cases he : p = s.endPos
        · simp [explore, hv, get, node, fromNode, he, Linden.Tree.first] at hit
        by_cases hc : p.get he = c
        · apply extend (.char (Nat.zero_le _) hp node he hc)
          simpa [explore, hv, get, node, fromNode, he, hc] using hit
        · simp [explore, hv, get, node, fromNode, he, hc, Linden.Tree.first] at hit
      | sparse cs next =>
        by_cases he : p = s.endPos
        · simp [explore, hv, get, node, fromNode, he, Linden.Tree.first] at hit
        by_cases hc : p.get he ∈ cs
        · apply extend (.sparse (Nat.zero_le _) hp node he hc)
          simpa [explore, hv, get, node, fromNode, he, hc] using hit
        · simp [explore, hv, get, node, fromNode, he, hc, Linden.Tree.first] at hit
      | save i next =>
        apply extend (.save (Nat.zero_le _) hp node)
        simpa [explore, hv, get, node, fromNode] using hit
    · have get : (fromNFA nfa).code[pc]? = none := by
        have hnodes : ¬pc < nfa.nodes.size := hp
        rw [fromNFA, Array.getElem?_map, getElem?_neg nfa.nodes pc hnodes]
        rfl
      simp [explore, hv, get, Linden.Tree.first] at hit

/-- Every accepted compiled DFS result has a capture derivation. The
unbounded slot function is exactly the replay of its NFA update trace,
including for expressions that reuse a tag inside itself. -/
theorem anchoredFirst_compile_captures_history {s : String} {e : Expr} {p q : Pos s}
    {slots : Slots s}
    (hit : anchoredFirst (fromNFA (NFA.compile e)).code (NFA.compile e).start p = some (q, slots)) :
    ∃ groups updates, e.Captures p q groups ∧ NFA.EquivUpdate groups updates ∧
      slots = historySlots updates := by
  have hit' : (explore (fromNFA (NFA.compile e)).code (budget (fromNFA (NFA.compile e)).code.size p [])
      (NFA.compile e).start p [] (historySlots [])).first = some (q, slots) := hit
  obtain ⟨k, hk, updates, done, path, eq⟩ := explore_first_path hit'
  have hk0 := (NFA.done_iff_zero_compile k hk).mp done
  subst k
  rcases path with ⟨hstart, _, _⟩ | path
  · exact (Nat.ne_of_gt NFA.lt_zero_start_compile hstart).elim
  · obtain ⟨groups, equiv, caps⟩ := NFA.captures_of_path_compile rfl (path.compile_liftBound rfl)
    exact ⟨groups, updates, caps, equiv, eq⟩

private theorem historySlots_equivPos {s : String} {n i : Nat} (hi : i < n)
    (updates : List (Nat × Pos s)) :
    equivPos (historySlots updates i) (materializeUpdates n updates)[i] := by
  induction updates using List.reverseRecOn with
  | nil => simp [historySlots]
  | append_singleton updates update ih =>
    obtain ⟨j, p⟩ := update
    by_cases eq : i = j
    · subst j
      simp
    · simpa [eq, Ne.symm eq] using ih

private theorem equivPos_injective {s : String} {a b : Option (Pos s)} {c : PosPlusOne s}
    (ha : equivPos a c) (hb : equivPos b c) : a = b := by
  cases a <;> cases b <;> simp_all
  · exact PosPlusOne.pos_ne_sentinel hb
  · exact PosPlusOne.pos_inj hb

/-- On a disjoint compiled expression, both slots of every tag are the
endpoints of the same materialized capture (or are both unset). -/
theorem anchoredFirst_compile_captures {s : String} {e : Expr} {p q : Pos s} {slots : Slots s}
    (disj : e.Disjoint)
    (hit : anchoredFirst (fromNFA (NFA.compile e)).code (NFA.compile e).start p = some (q, slots)) :
    ∃ groups, e.Captures p q groups ∧ ∀ tag,
      slots (2 * tag) = (materializeRegexGroups groups tag).map Prod.fst ∧
      slots (2 * tag + 1) = (materializeRegexGroups groups tag).map Prod.snd := by
  obtain ⟨groups, updates, caps, trace, rfl⟩ := anchoredFirst_compile_captures_history hit
  refine ⟨groups, caps, fun tag => ?_⟩
  have h₀ : 2 * tag < 2 * tag + 2 := by omega
  have h₁ : 2 * tag + 1 < 2 * tag + 2 := by omega
  have eq := trace.materialize (n := 2 * tag + 2) caps disj tag
  exact ⟨equivPos_injective (historySlots_equivPos h₀ updates) (eq.1 h₀),
    equivPos_injective (historySlots_equivPos h₁ updates) (eq.2 h₁)⟩

/-- For the wrapper used by search regexes, group zero records exactly the
start tried by DFS and the endpoint of its winning path. -/
theorem anchoredFirst_compile_group_zero {s : String} {e : Expr} {p q : Pos s} {slots : Slots s}
    (disj : (Expr.group 0 e).Disjoint)
    (hit : anchoredFirst (fromNFA (NFA.compile (.group 0 e))).code
      (NFA.compile (.group 0 e)).start p = some (q, slots)) :
    slots 0 = some p ∧ slots 1 = some q := by
  obtain ⟨groups, caps, project⟩ := anchoredFirst_compile_captures disj hit
  cases caps
  simpa using project 0

private theorem compiled_result_contract {s : String} {e : Expr} {p q : Pos s} {slots : Slots s}
    (disj : e.Disjoint)
    (hit : anchoredFirst (fromNFA (NFA.compile e)).code (NFA.compile e).start p = some (q, slots)) :
    ∃ groups, e.Captures p q groups ∧ ∀ tag,
      slots (2 * tag) = (materializeRegexGroups groups tag).map Prod.fst ∧
      slots (2 * tag + 1) = (materializeRegexGroups groups tag).map Prod.snd :=
  anchoredFirst_compile_captures disj hit

private theorem group_zero_contract {s : String} {e : Expr} {p q : Pos s} {slots : Slots s}
    (disj : (Expr.group 0 e).Disjoint)
    (hit : anchoredFirst (fromNFA (NFA.compile (.group 0 e))).code
      (NFA.compile (.group 0 e)).start p = some (q, slots)) :
    slots 0 = some p ∧ slots 1 = some q :=
  anchoredFirst_compile_group_zero disj hit

end Regex.Data.Expr.Ordered

end
