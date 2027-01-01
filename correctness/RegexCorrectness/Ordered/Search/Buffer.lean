module

public import RegexCorrectness.Ordered.PikeVM.Unanchored
public import RegexCorrectness.Ordered.BoundedBacktracker.Correctness
import all RegexCorrectness.Backtracker.Refinement
import all RegexCorrectness.VM.Correspondence.Refinement.Refinement
public import RegexCorrectness.Ordered.Search.BufferProjection

open String (Pos)

@[expose] public section

open Regex.NFA.Semantics.Backtracking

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

/-- The production bounded backtracker agrees with ordered DFS for every buffer size.
The projection retains exactly those slots that fit in the buffer. -/
theorem captureNextBuf_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (n : Nat) (p : Pos s) :
    captureNextBuf nfa wf n p =
      (firstAtOrAfter nfa.nodes nfa.start p).map (fun (_, _, slots) => slotsBuffer n slots) := by
  have eq := congrArg (Option.map (fun r : Pos s × Slots s => slotsBuffer n r.2))
    (captureNextWithEnd_eq_firstAtOrAfter nfa wf p)
  rw [captureNextBuf, ← captureNext.refines nfa wf n p, ← captureNextWithEnd_erase]
  simpa only [materializeResult, Option.map_map, Function.comp_def, slotsBuffer_historySlots] using eq

end Regex.Backtracker

end