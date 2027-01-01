module

open String (Pos)

@[expose]
public section

namespace Regex.NFA.Semantics.Backtracking

abbrev Slots (s : String) := Nat → Option (Pos s)

/-- Replay capture writes into the slot function used by `explore`. -/
def historySlots {s : String} (h : List (Nat × Pos s)) : Slots s :=
  h.foldl (fun slots (i, p) j => if j = i then some p else slots j) (fun _ => none)

@[simp] theorem historySlots_snoc {s : String} (h : List (Nat × Pos s)) (i : Nat) (p : Pos s) :
    historySlots (h ++ [(i, p)]) = fun j => if j = i then some p else historySlots h j := by
  simp [historySlots, List.foldl_append]

end Regex.NFA.Semantics.Backtracking

end
