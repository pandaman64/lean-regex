module

import all RegexCorrectnessVibe.ExprTree.Basic
import RegexCorrectnessVibe.Backtracking.Fuel

open String (Pos)
open Regex.NFA.Semantics.Backtracking (Tree Slots historySlots explore budget budget_cons budget_next)

namespace Regex.Data.Expr.Ordered

/-- A step agrees with an NFA node if it has the same effect and the ordered
successors are related. The relation is independent of the input and captures. -/
private inductive StepMatches (R : Continuation → Nat → Prop) : Step → NFA.Node → Prop where
  | reject : StepMatches R .reject .fail
  | accept : StepMatches R .accept .done
  | epsilon {next pc} : R next pc → StepMatches R (.epsilon next) (.epsilon pc)
  | anchor {a next pc} : R next pc → StepMatches R (.anchor a next) (.anchor a pc)
  | char {c next pc} : R next pc → StepMatches R (.char c next) (.char c pc)
  | classes {cs next pc} : R next pc → StepMatches R (.classes cs next) (.sparse cs pc)
  | save {i next pc} : R next pc → StepMatches R (.save i next) (.save i pc)
  | choice {l r i j} : R l i → R r j → StepMatches R (.choice l r) (.split i j)

private structure Simulation (R : Continuation → Nat → Prop) (labels : Array Key)
    (code : Array NFA.Node) : Prop where
  unique : labels.toList.Nodup
  step : ∀ {k pc}, R k pc → ∃ key action rest node,
    k = (key, action) :: rest ∧ labels[pc]? = some key ∧ code[pc]? = some node ∧
    StepMatches R (expand key action rest) node

private def Available (labels : Array Key) (fresh : List Key) (seen : List Nat) : Prop :=
  ∀ i key, labels[i]? = some key → (key ∈ fresh ↔ i ∉ seen)

private theorem label_unique {labels : Array Key} (nd : labels.toList.Nodup) {i j : Nat}
    {key : Key} (hi : labels[i]? = some key) (hj : labels[j]? = some key) : i = j := by
  rw [← Array.getElem?_toList] at hi hj
  obtain ⟨bi, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨bj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  exact (nd.getElem_inj (hi := bi) (hj := bj)).mp (ei.trans ej.symm)

private theorem Available.erase {labels : Array Key} {fresh : List Key} {seen : List Nat}
    (agree : Available labels fresh seen) (nd : fresh.Nodup) (unique : labels.toList.Nodup)
    {pc : Nat} {key : Key} (hpc : labels[pc]? = some key) :
    Available labels (fresh.erase key) (pc :: seen) := by
  intro i x hx
  have same : x = key ↔ i = pc := by
    constructor
    · rintro rfl
      exact label_unique unique hx hpc
    · rintro rfl
      exact Option.some.inj (hx.symm.trans hpc)
  simp [nd.mem_erase_iff, agree i x hx, same]

private def project {s : String} (tree : Tree (Result s)) : Tree (Pos s × Slots s) :=
  tree.bind fun (q, writes) => .done (q, historySlots writes)

/-- One-step simulation lifts to equality of the whole tree, not just its
first leaf. Both sides may start with a nonempty local history and writes. -/
private theorem run_eq_explore {R : Continuation → Nat → Prop} {labels : Array Key}
    {code : Array NFA.Node} (sim : Simulation R labels code) {all : List Key}
    (allNd : all.Nodup) (reset : Available labels all []) {s : String} {n pc : Nat}
    {k : Continuation} {p : Pos s} {fresh : List Key} {seen : List Nat}
    {writes : List (Nat × Pos s)} (hrel : R k pc) (havail : Available labels fresh seen)
    (freshNd : fresh.Nodup) (seenNd : seen.Nodup) (bounds : ∀ i ∈ seen, i < code.size)
    (fuel : budget code.size p seen ≤ n) :
    project (run all k p fresh writes) = explore code n pc p seen (historySlots writes.reverse) := by
  induction n generalizing k pc p fresh seen writes with
  | zero => unfold budget at fuel; omega
  | succ n ih =>
    obtain ⟨key, action, rest, node, rfl, hlabel, hnode, hstep⟩ := sim.step hrel
    by_cases hvis : pc ∈ seen
    · have miss : key ∉ fresh := fun h => ((havail pc key hlabel).mp h) hvis
      rw [run]
      simp [miss, explore, hvis, project, Tree.bind]
    · have hit := (havail pc key hlabel).mpr hvis
      have hpc := (Array.getElem?_eq_some_iff.mp hnode).choose
      obtain ⟨seenNd', bounds', shrink⟩ := budget_cons p hvis hpc seenNd bounds
      have avail' := havail.erase freshNd sim.unique hlabel
      have stay {k' pc' ws} (r : R k' pc') :
          project (run all k' p (fresh.erase key) ws) =
            explore code n pc' p (pc :: seen) (historySlots ws.reverse) :=
        ih r avail' (freshNd.erase key) seenNd' bounds' (by omega)
      have advance {k' pc'} (r : R k' pc') (h : p ≠ s.endPos) :
          project (run all k' (p.next h) all writes) =
            explore code n pc' (p.next h) [] (historySlots writes.reverse) := by
        have shrink := budget_next code.size seen h
        exact ih r reset allNd (by simp) (by simp) (by omega)
      rw [run]
      simp only [hit, dite_true, explore, hvis, ite_false, hnode]
      generalize he : expand key action rest = instr at hstep ⊢
      cases hstep <;> dsimp only
      case reject => rfl
      case accept => rfl
      case epsilon r => exact stay r
      case anchor r => split <;> first | exact stay r | rfl
      case char r =>
        split
        next h => split <;> first | exact advance r h | rfl
        next => rfl
      case classes r =>
        split
        next h => split <;> first | exact advance r h | rfl
        next => rfl
      case save r => simpa [List.reverse_cons] using (stay (ws := (_, p) :: writes) r)
      case choice l r =>
        change Tree.fork (project _) (project _) = _
        rw [stay l, stay r]

end Regex.Data.Expr.Ordered
