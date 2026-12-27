module

import all Regex.VM.Basic
public import Regex.VM

open String (Pos)

public section

namespace Regex.VM

/-- The production unanchored PikeVM driver, retaining the position where its
winning candidate was accepted. A candidate keeps its endpoint while higher
priority threads continue, and start threads are injected only until a match
has been found. -/
def captureNextWithEnd {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) : Option (Pos s × σ.Update) :=
  let updates : Vector σ.Update nfa.size := Vector.replicate nfa.size σ.empty
  let (matched, current) := εClosure σ nfa wf p .none ⟨.empty, updates⟩
    [(σ.empty, ⟨nfa.start, wf.start_lt⟩)]
  go p (matched.map (p, ·)) current ⟨.empty, updates⟩
where
  go (p : Pos s) (matched : Option (Pos s × σ.Update)) (current next : SearchState σ nfa) :
      Option (Pos s × σ.Update) :=
    if h : p = s.endPos then matched
    else if current.states.isEmpty && matched.isSome then matched
    else
      let q := p.next h
      let stepped := eachStepChar σ nfa wf p h current next
      let matched' := stepped.1.map (q, ·) <|> matched
      let cleared := ⟨current.states.clear, current.updates⟩
      if matched'.isNone then
        let expanded := εClosure σ nfa wf q .none stepped.2 [(σ.empty, ⟨nfa.start, wf.start_lt⟩)]
        go q (expanded.1.map (q, ·)) expanded.2 cleared
      else
        go q matched' stepped.2 cleared
  termination_by p

private theorem captureNextWithEnd_go_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) (matched : Option (Pos s × σ.Update))
    (current next : SearchState σ nfa) :
    (captureNextWithEnd.go σ nfa wf p matched current next).map Prod.snd =
      captureNext.go σ nfa wf p (matched.map Prod.snd) current next := by
  rw [captureNextWithEnd.go, captureNext.go]
  by_cases h : p = s.endPos
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, Option.isSome_map]
    split
    · rfl
    · let stepped := eachStepChar σ nfa wf p h current next
      have hm : ((stepped.1.map (p.next h, ·)) <|> matched).map Prod.snd =
          (stepped.1 <|> matched.map Prod.snd) := by
        cases stepped.1 <;> rfl
      have hn := congrArg Option.isNone hm
      simp only [Option.isNone_map] at hn
      rw [← hn]
      split
      · rw [captureNextWithEnd_go_erase]
        cases (εClosure σ nfa wf (p.next h) .none stepped.2
          [(σ.empty, ⟨nfa.start, wf.start_lt⟩)]).1 <;> rfl
      · rw [captureNextWithEnd_go_erase, hm]
termination_by p

/-- Forgetting the endpoint gives the real production result, including the
same strategy update or failure. -/
theorem captureNextWithEnd_erase {s : String} (σ : Strategy s) (nfa : NFA)
    (wf : nfa.WellFormed) (p : Pos s) :
    (captureNextWithEnd σ nfa wf p).map Prod.snd = captureNext σ nfa wf p := by
  unfold captureNextWithEnd captureNext
  dsimp only
  rcases εClosure σ nfa wf p none ⟨.empty, Vector.replicate nfa.size σ.empty⟩
    [(σ.empty, ⟨nfa.start, wf.start_lt⟩)] with ⟨matched, current⟩
  rw [captureNextWithEnd_go_erase]
  cases matched <;> rfl

end Regex.VM

end
