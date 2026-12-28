module

import all RegexCorrectnessVibe.BoundedBacktracker.Projection
import all RegexCorrectnessVibe.BoundedBacktracker.Reference
public import RegexCorrectnessVibe.Backtracking.Search
public import RegexCorrectnessVibe.BoundedBacktracker.Projection
import all Regex.Data.BVPos

open Regex.Data (BitMatrix BVPos)
open Regex.Backtracker
open Regex.NFA.Semantics.Backtracking
open String (Pos)

namespace Regex.NFA.Semantics.BoundedBacktracker

private def eraseThread {s : String} {nfa : NFA} (t : Thread nfa s) : Reference.Config s :=
  ((t.1.val, t.2.1), t.2.2)

private def eraseKey {s : String} {nfa : NFA} (k : Key nfa s) : Reference.Key s :=
  (k.1.val, k.2)

private def eraseSeen {s : String} {nfa : NFA} (seen : Key nfa s → Prop)
    (k : Reference.Key s) : Prop := ∃ b, eraseKey b = k ∧ seen b

private theorem eraseKey_injective {s : String} {nfa : NFA} {a b : Key nfa s}
    (eq : eraseKey a = eraseKey b) : a = b :=
  Prod.ext (Fin.ext (congrArg Prod.fst eq)) (congrArg (fun k : Reference.Key s => k.2) eq)

private theorem eraseSeen_here {s : String} {nfa : NFA} (seen : Key nfa s → Prop) (k : Key nfa s) :
    eraseSeen seen (eraseKey k) ↔ seen k := by
  constructor
  · rintro ⟨b, eq, hit⟩
    exact eraseKey_injective eq ▸ hit
  · exact fun hit => ⟨k, rfl, hit⟩

private theorem eraseSeen_insert {s : String} {nfa : NFA} (seen : Key nfa s → Prop) (t : Thread nfa s) :
    eraseSeen (fun k => k = threadKey t ∨ seen k) = fun k => k = (eraseThread t).1 ∨ eraseSeen seen k := by
  funext k
  apply propext
  constructor
  · rintro ⟨b, eq, rfl | old⟩
    · exact .inl eq.symm
    · exact .inr ⟨b, eq, old⟩
  · rintro (rfl | ⟨b, eq, old⟩)
    · exact ⟨threadKey t, rfl, .inl rfl⟩
    · exact ⟨b, eq, .inr old⟩

private theorem erase_accept {s : String} {nfa : NFA} (t : Thread nfa s) :
    Reference.accept nfa.nodes (eraseThread t).1 = accepts (threadKey t) := by
  simp only [Reference.accept, accepts, eraseThread, threadKey,
    getElem?_pos nfa.nodes t.1.val t.1.isLt, Option.any_some]
  rfl

private theorem erase_childrenOf {s : String} {nfa : NFA} (p : Pos s) (slots : Slots s)
    (node : NFA.Node) (bounds : node.inBounds nfa.size) :
    (childrenOf p slots node bounds).map eraseThread = (Reference.nodeEdges p node).map
      (fun (k, write) => (k, write.elim slots fun i j => if j = i then some p else slots j)) := by
  cases node <;> simp only [childrenOf, Reference.nodeEdges, eraseThread, List.map_cons, List.map_nil,
    Option.elim_none, Option.elim_some]
  case anchor => split <;> simp [eraseThread, *]
  all_goals
    by_cases h : p ≠ s.endPos
    · simp only [dite_eq_left h]
      split <;> simp [eraseThread, *]
    · simp [h]

private theorem erase_children {s : String} {nfa : NFA} (wf : nfa.WellFormed) (t : Thread nfa s) :
    (children wf t).map eraseThread = Reference.children nfa.nodes (eraseThread t) := by
  simp only [children, Reference.children, Reference.edges, eraseThread,
    getElem?_pos nfa.nodes t.1.val t.1.isLt, Option.elim_some]
  exact erase_childrenOf _ _ _ _

private theorem erase_run {s : String} {nfa : NFA} (wf : nfa.WellFormed)
    {seen final : Key nfa s → Prop} {ts : List (Thread nfa s)} {hit : Option (Thread nfa s)}
    (run : Priority.Run threadKey accepts (children wf) seen ts hit final) :
    Priority.Run Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes)
      (eraseSeen seen) (ts.map eraseThread) (hit.map eraseThread) (eraseSeen final) := by
  induction run with
  | empty => exact .empty
  | skip h _ ih => exact .skip ((eraseSeen_here _ _).mpr h) ih
  | found fresh yes =>
    simp only [List.map_cons, Option.map_some, eraseSeen_insert]
    exact .found (fun h => fresh ((eraseSeen_here _ _).mp h)) ((erase_accept _).trans yes)
  | step fresh no _ ih =>
    rw [List.map_append, erase_children wf, eraseSeen_insert] at ih
    exact .step (fun h => fresh ((eraseSeen_here _ _).mp h)) ((erase_accept _).trans no) ih

private def observe {s : String} {nfa : NFA} {start : Pos s}
    (t : StackEntry (HistoryStrategy s) nfa start) : Pos s × Slots s :=
  (t.pos.current, historySlots t.update)

private theorem initial_covered {s : String} {nfa : NFA} {start : Pos s} :
    Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (eraseSeen (projectSeen (nfa := nfa) (startPos := start) (BitMatrix.zero _ _))) := by
  rw [projectSeen_zero]
  constructor <;> simp [eraseSeen]

/-- A single production DFS attempt has the reference endpoint and all reference slots.
The coverage premise permits both a fresh matrix and reuse after failed starts. -/
private theorem anchored {s : String} (nfa : NFA) (wf : nfa.WellFormed) {start : Pos s}
    (p : BVPos start) (visited : BitMatrix nfa.size (start.remainingBytes + 1))
    (covered : Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (eraseSeen (projectSeen (nfa := nfa) visited))) :
    let res := captureNextAuxEndpoint (HistoryStrategy s) nfa wf start visited
      [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩]
    res.1.map observe = firstAt nfa.nodes nfa.start p.current ∧
      (res.1 = none → Priority.Covered Prod.fst (Reference.accept nfa.nodes)
        (Reference.children nfa.nodes) [] (eraseSeen (projectSeen (nfa := nfa) res.2))) := by
  have run := erase_run wf (captureNextAuxEndpoint_run nfa wf start visited
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩])
  dsimp only
  constructor
  · have eq := Reference.run_result_eq_firstAt run covered
    rw [Option.map_map, Option.map_map] at eq
    exact eq
  · intro failed
    rw [failed] at run
    exact run.covered_of_failure (Reference.respectsKey _) covered

/-- Observe just one start of the production traversal, without advancing on failure. -/
public def captureAnchoredSlots {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s) :
    Option (Pos s × Slots s) :=
  (captureNextAuxEndpoint (HistoryStrategy s) nfa wf p (BitMatrix.zero _ _)
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, BVPos.start p⟩]).1.map observe

/-- The bounded traversal agrees with ordered DFS at an exact start. -/
public theorem captureAnchoredSlots_eq_firstAt {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) : captureAnchoredSlots nfa wf p = firstAt nfa.nodes nfa.start p :=
  (anchored nfa wf (BVPos.start p) (BitMatrix.zero _ _) initial_covered).1

private theorem go_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed) {start : Pos s}
    (p : BVPos start) (visited : BitMatrix nfa.size (start.remainingBytes + 1))
    (covered : Priority.Covered Prod.fst (Reference.accept nfa.nodes) (Reference.children nfa.nodes) []
      (eraseSeen (projectSeen (nfa := nfa) visited))) :
    (captureNextEndpoint.go (HistoryStrategy s) nfa wf start p visited).map
        (fun (q, hist) => (q, historySlots hist)) =
      (firstAtOrAfter nfa.nodes nfa.start p.current).map Prod.snd := by
  have agree := anchored nfa wf p visited covered
  dsimp only at agree
  rw [captureNextEndpoint.go, firstAtOrAfter_eq]
  generalize h : captureNextAuxEndpoint (HistoryStrategy s) nfa wf start visited
    [⟨(HistoryStrategy s).empty, ⟨nfa.start, wf.start_lt⟩, p⟩] = res at agree ⊢
  obtain ⟨result, visited'⟩ := res
  rw [← agree.1]
  cases result with
  | some e => rfl
  | none =>
    by_cases hn : p ≠ s.endBVPos start
    · have hp := BVPos.ne_end_iff_current_ne_end.mp hn
      simp only [Option.map_none, dite_eq_left hn, dite_eq_right hp]
      exact go_eq_firstAtOrAfter nfa wf (p.next hn) visited' (agree.2 rfl)
    · have hp : p.current = s.endPos := by
        rw [ne_eq, Decidable.not_not] at hn
        rw [hn]
        rfl
      simp [hn, hp]
termination_by p

/-- Production bounded DFS chooses the same endpoint and capture slots as ordered backtracking. -/
public theorem captureNextEndpoint_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) :
    (captureNextEndpoint (HistoryStrategy s) nfa wf p).map (fun (q, h) => (q, historySlots h)) =
      (firstAtOrAfter nfa.nodes nfa.start p).map Prod.snd :=
  go_eq_firstAtOrAfter nfa wf (BVPos.start p) (BitMatrix.zero _ _) initial_covered

end Regex.NFA.Semantics.BoundedBacktracker
