module

import all Regex.VM.Basic
public import RegexCorrectnessVibe.Linden
public import Regex.VM

open String (Pos)

public section

namespace Regex.VM

/-- The production PikeVM's epsilon closure and character step, with exactly
one initial thread and no unanchored restarts. -/
def captureAnchored {s : String} (σ : Strategy s) (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) : Option σ.Update :=
  let updates : Vector σ.Update nfa.size := Vector.replicate nfa.size σ.empty
  let (matched, current) := εClosure σ nfa wf p .none ⟨.empty, updates⟩
    [(σ.empty, ⟨nfa.start, wf.start_lt⟩)]
  go p matched current ⟨.empty, updates⟩
where
  go (p : Pos s) (matched : Option σ.Update) (current next : SearchState σ nfa) :
      Option σ.Update :=
    if h : p = s.endPos then matched
    else if current.states.isEmpty then matched
    else
      let (newMatch, frontier) := eachStepChar σ nfa wf p h current next
      go (p.next h) (newMatch <|> matched) frontier ⟨current.states.clear, current.updates⟩
  termination_by p

/-- The anchored PikeVM driver with the winning match's endpoint. Positions are
recorded when a candidate is found, not when the search stops, since an
earlier candidate can survive a failed higher-priority continuation. -/
def captureAnchoredWithEnd {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) : Option (Pos s × σ.Update) :=
  let updates : Vector σ.Update nfa.size := Vector.replicate nfa.size σ.empty
  let (matched, current) := εClosure σ nfa wf p .none ⟨.empty, updates⟩
    [(σ.empty, ⟨nfa.start, wf.start_lt⟩)]
  go p (matched.map (p, ·)) current ⟨.empty, updates⟩
where
  go (p : Pos s) (matched : Option (Pos s × σ.Update)) (current next : SearchState σ nfa) :
      Option (Pos s × σ.Update) :=
    if h : p = s.endPos then matched
    else if current.states.isEmpty then matched
    else
      let q := p.next h
      let (newMatch, frontier) := eachStepChar σ nfa wf p h current next
      go q (newMatch.map (q, ·) <|> matched) frontier ⟨current.states.clear, current.updates⟩
  termination_by p

private theorem captureAnchoredWithEnd_go_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) (matched : Option (Pos s × σ.Update))
    (current next : SearchState σ nfa) :
    (captureAnchoredWithEnd.go σ nfa wf p matched current next).map Prod.snd =
      captureAnchored.go σ nfa wf p (matched.map Prod.snd) current next := by
  rw [captureAnchoredWithEnd.go, captureAnchored.go]
  by_cases h : p = s.endPos
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h]
    split
    · rfl
    · rw [captureAnchoredWithEnd_go_erase]
      cases (eachStepChar σ nfa wf p h current next).1 <;> rfl
termination_by p

/-- Forgetting the endpoint leaves the original anchored result, including the
same strategy update or failure. -/
theorem captureAnchoredWithEnd_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) :
    (captureAnchoredWithEnd σ nfa wf p).map Prod.snd = captureAnchored σ nfa wf p := by
  unfold captureAnchoredWithEnd captureAnchored
  dsimp only
  rcases εClosure σ nfa wf p none ⟨.empty, Vector.replicate nfa.size σ.empty⟩
    [(σ.empty, ⟨nfa.start, wf.start_lt⟩)] with ⟨matched, current⟩
  rw [captureAnchoredWithEnd_go_erase]
  cases matched <;> rfl

/-- At end of input, any winning candidate ends at the supplied position. -/
theorem captureAnchoredWithEnd_at_end {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) : captureAnchoredWithEnd σ nfa wf s.endPos =
      (captureAnchored σ nfa wf s.endPos).map (s.endPos, ·) := by
  unfold captureAnchoredWithEnd captureAnchored
  dsimp only
  rw [captureAnchoredWithEnd.go, captureAnchored.go]
  simp

end Regex.VM

namespace Regex.Data.Expr.Linden

/-- All original group tags are strictly below this bound. -/
def captureBound : Expr → Nat
  | .group tag e => max (tag + 1) (captureBound e)
  | .concat l r | .alternate l r => max (captureBound l) (captureBound r)
  | .star _ e => captureBound e
  | _ => 0

/-- Observe the real VM steps from `p`. A fresh synthetic group records the
whole match's endpoint; it is not included in the reported capture slots. -/
def observeAnchored {s : String} (e : Expr) (p : Pos s) (tags : List Nat) : Observation := do
  let bound := captureBound e
  let hist ← Regex.VM.captureAnchored (Regex.HistoryStrategy s)
    (Regex.NFA.compile (.group bound e)) Regex.NFA.compile_wf p
  let writes := (show List (Nat × Pos s) from hist).reverse
  let get := fun i => (writes.find? (fun x => x.1 == i)).map (fun x => x.2.offset.byteIdx)
  let q ← get (2 * bound + 1)
  return (q, tags.map fun tag => if tag < bound then
    (do return (← get (2 * tag), ← get (2 * tag + 1))) else none)

end Regex.Data.Expr.Linden

end
