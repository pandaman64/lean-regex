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
