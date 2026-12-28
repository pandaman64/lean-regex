module

public import RegexCorrectnessVibe.PikeVM.Unanchored
public import RegexCorrectnessVibe.BoundedBacktracker.Correctness
import all RegexCorrectness.Backtracker.Refinement
import all RegexCorrectness.VM.Correspondence.Refinement.Refinement
public import RegexCorrectness.Strategy.Materialize.Lemmas

open String (Pos)
open Regex.Strategy (materializeUpdates materializeUpdates_snoc)

@[expose] public section

open Regex.NFA.Semantics.Backtracking

namespace Regex.Strategy

/-- Project the ordered slot function to the public engine's bounded buffer. -/
def slotsBuffer {s : String} (n : Nat) (slots : Slots s) : Buffer s n :=
  Vector.ofFn fun i => (slots i.val).elim (.sentinel s) .pos

theorem slotsBuffer_historySlots {s : String} (n : Nat) (h : List (Nat × Pos s)) :
    slotsBuffer n (historySlots h) = materializeUpdates n h := by
  induction h using List.reverseRecOn with
  | nil => ext i hi; simp [slotsBuffer, historySlots]
  | append_singleton h x ih =>
    obtain ⟨j, p⟩ := x
    rw [historySlots_snoc, materializeUpdates_snoc, ← ih]
    ext i hi
    by_cases eq : i = j
    · subst j; simp [slotsBuffer]
    · simp [slotsBuffer, eq, Ne.symm eq]

end Regex.Strategy

namespace Regex.VM

open Regex.Strategy (slotsBuffer slotsBuffer_historySlots)

theorem captureNextBuf_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (n : Nat) (p : Pos s) :
    captureNextBuf nfa wf n p =
      (firstAtOrAfter nfa.nodes nfa.start p).map (fun (_, _, slots) => slotsBuffer n slots) := by
  have eq := congrArg (Option.map (slotsBuffer (s := s) n)) (captureNext_eq_firstAtOrAfter_slots nfa wf p)
  rw [captureNextBuf, ← captureNext.refines (pos := p) (nfa := nfa) (wf := wf) (bufferSize := n)]
  simpa only [Option.map_map, Function.comp_def, slotsBuffer_historySlots] using eq

end Regex.VM

namespace Regex.Backtracker

open Regex.Strategy (slotsBuffer slotsBuffer_historySlots)
open Regex.NFA.Semantics.BoundedBacktracker

/-- The production bounded backtracker agrees with ordered DFS for every buffer size.
The projection retains exactly those slots that fit in the buffer. -/
theorem captureNextBuf_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (n : Nat) (p : Pos s) :
    captureNextBuf nfa wf n p =
      (firstAtOrAfter nfa.nodes nfa.start p).map (fun (_, _, slots) => slotsBuffer n slots) := by
  have eq := congrArg (Option.map (fun r : Pos s × Slots s => slotsBuffer n r.2))
    (captureNextEndpoint_eq_firstAtOrAfter nfa wf p)
  rw [captureNextBuf, ← captureNext.refines nfa wf n p, ← captureNextEndpoint_erase]
  simpa only [materializeResult, Option.map_map, Function.comp_def, slotsBuffer_historySlots] using eq

end Regex.Backtracker

end
