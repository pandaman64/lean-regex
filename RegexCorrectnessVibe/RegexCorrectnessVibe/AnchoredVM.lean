module

import all Regex.VM.Basic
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

end Regex.VM

end
