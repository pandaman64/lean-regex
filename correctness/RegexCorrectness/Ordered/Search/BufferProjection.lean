module

public import RegexCorrectness.Ordered.Backtracking.Slots
public import Regex.Strategy
public import RegexCorrectness.Strategy.Materialize.Lemmas

open String (Pos)
open Regex.NFA.Semantics.Backtracking

@[expose] public section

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

end
