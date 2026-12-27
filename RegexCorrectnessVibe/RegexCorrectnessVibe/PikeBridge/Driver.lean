module

import all Regex.VM.Basic
import all Regex.Data.SparseSet.Basic
import all RegexCorrectness.VM.CharStep.Basic
public import RegexCorrectnessVibe.AnchoredVM
import all RegexCorrectnessVibe.AnchoredVM
public import RegexCorrectnessVibe.PikeBridge.Projection
import all RegexCorrectnessVibe.PikeBridge.Projection
import all RegexCorrectnessVibe.PikeBridge.Closure

/-!
# Anchored PikeVM correctness for arbitrary well-formed NFAs

Lift the single-step projection through the frontier scan and driver.
The invariant keeps the current accept candidate below higher-priority work.
-/

open String (Pos)
open Regex (NFA HistoryStrategy)
open Regex.VM (εStack εClosure)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

private theorem eachStepChar_go_preserves_resume {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (ne : p ≠ s.endPos) (current next : Regex.VM.SearchState (HistoryStrategy s) nfa)
    (i : Nat) (hle : i ≤ current.states.count) :
    let code := (fromNFA nfa).code
    let q := p.next ne
    let suffix := (frames current).drop i
    let out := Regex.VM.eachStepChar.go (HistoryStrategy s) nfa wf p ne current i hle next
    FrontierCoverage code q [] (seenStates next.states) (readyFrame next) →
    frameFirst (acceptAt code q) (readyFrame next) = none →
    FrontierCoverage code q [] (seenStates out.2.states) (readyFrame out.2) ∧
    frameFirst (acceptAt code q) (readyFrame out.2) = out.1.map (fun h => (q, historySlots h)) ∧
    (frameFirst (resumeFrame code q) (readyFrame out.2) <|> frameFirst (acceptAt code p) suffix) =
      (frameFirst (resumeFrame code q) (readyFrame next) <|> frameFirst (resumeFrame code p) suffix) := by
  induction i, hle, next using Regex.VM.eachStepChar.go.induct' (HistoryStrategy s) nfa wf p ne current with
  | base next =>
    rw [Regex.VM.eachStepChar.go_base, frames_drop_count]
    exact fun cov noneAccept => ⟨cov, noneAccept, rfl⟩
  | done i hlt next hn =>
    rw [Regex.VM.eachStepChar.go_done hlt hn, frames_drop_cons current i hlt]
    dsimp only
    intro cov noneAccept
    refine ⟨cov, noneAccept, ?_⟩
    simp [frameFirst, acceptAt, resumeFrame, fromNFA_get? nfa current.states[i], hn, fromNode, Control.isAccept]
  | found i hlt next hn matched next' eq someMatch =>
    rw [Regex.VM.eachStepChar.go_found hlt hn eq someMatch, frames_drop_cons current i hlt]
    dsimp only
    intro cov noneAccept
    have nac : (fromNode nfa[current.states[i]]).isAccept = false := by
      cases h : nfa[current.states[i]] <;> simp_all [fromNode, Control.isAccept]
    have hs := stepChar_preserves_resume nfa wf p ne current.updates next current.states[i] nac cov
    have ha := stepChar_accept_eq nfa wf p ne current.updates next current.states[i] noneAccept
    rw [eq] at hs ha
    refine ⟨hs.1, ha, ?_⟩
    have success := resume_some_of_accept (ha ▸ show (matched.map (fun h => (p.next ne, historySlots h))).isSome by
      simpa using someMatch)
    dsimp only at success hs
    simp only [frameFirst]
    have assoc (a b c : Option (Pos s × Slots s)) : (a <|> (b <|> c)) = ((a <|> b) <|> c) := by
      cases a <;> rfl
    conv => rhs; rw [assoc]; lhs; exact hs.2.symm
    have absorbing {v : Option (Pos s × Slots s)} (hv : v.isSome) (a b : Option (Pos s × Slots s)) :
        (v <|> a) = (v <|> b) := by cases v <;> simp_all
    exact absorbing success _ _
  | not_found i hlt next hn matched next' eq noMatch ih =>
    rw [Regex.VM.eachStepChar.go_not_found hlt hn eq noMatch, frames_drop_cons current i hlt]
    dsimp only
    intro cov noneAccept
    have nac : (fromNode nfa[current.states[i]]).isAccept = false := by
      cases h : nfa[current.states[i]] <;> simp_all [fromNode, Control.isAccept]
    have hs := stepChar_preserves_resume nfa wf p ne current.updates next current.states[i] nac cov
    have ha := stepChar_accept_eq nfa wf p ne current.updates next current.states[i] noneAccept
    rw [eq] at hs ha
    have z : matched = none := by cases matched <;> simp_all
    rw [z] at ha
    obtain ⟨hc, hm, hv⟩ := ih hs.1 ha
    refine ⟨hc, hm, ?_⟩
    simp only [frameFirst, acceptAt, fromNFA_get? nfa current.states[i], Option.any_some,
      nac, Bool.false_eq_true, ite_false]
    have left_id (a : Option (Pos s × Slots s)) : (none <|> a) = a := rfl
    rw [left_id, hv, hs.2]
    cases frameFirst (resumeFrame (fromNFA nfa).code (p.next ne)) (readyFrame next) <;> rfl

private def projectMatch {s : String} (m : Option (Pos s × (HistoryStrategy s).Update)) :
    Option (Pos s × Slots s) := m.map fun x => (x.1, historySlots x.2)

private theorem projectMatch_update {s : String} (p : Pos s) (a : Option (HistoryStrategy s).Update)
    (m : Option (Pos s × (HistoryStrategy s).Update)) :
    projectMatch (a.map (p, ·) <|> m) = (a.map (fun h => (p, historySlots h)) <|> projectMatch m) := by
  cases a <;> rfl

private theorem option_assoc {α : Type} (a b c : Option α) : ((a <|> b) <|> c) = (a <|> (b <|> c)) := by
  cases a <;> rfl

private theorem captureAnchoredWithEnd_go_preserves_resume {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (matched : Option (Pos s × (HistoryStrategy s).Update))
    (current next : Regex.VM.SearchState (HistoryStrategy s) nfa) (fresh : next.states.isEmpty)
    (consistent : (frameFirst (acceptAt (fromNFA nfa).code p) (readyFrame current) <|> projectMatch matched) =
      projectMatch matched) :
    projectMatch (Regex.VM.captureAnchoredWithEnd.go (HistoryStrategy s) nfa wf p matched current next) =
      (frameFirst (resumeFrame (fromNFA nfa).code p) (readyFrame current) <|> projectMatch matched) := by
  rw [Regex.VM.captureAnchoredWithEnd.go]
  by_cases hp : p = s.endPos
  · subst p
    have eof : resumeFrame (fromNFA nfa).code s.endPos = acceptAt (fromNFA nfa).code s.endPos := by
      funext t
      simp [resumeFrame, acceptAt]
    rw [eof, dite_eq_left rfl]
    exact consistent.symm
  · rw [dite_eq_right hp]
    split
    next h => simp [readyFrame, frames_of_empty current h, frameFirst]
    next h =>
      let code := (fromNFA nfa).code
      let q := p.next hp
      have hr : readyFrame next = [] := by simp [readyFrame, frames_of_empty next fresh]
      have cov := FrontierCoverage.empty code q
      rw [← seenStates_of_empty fresh, ← hr] at cov
      have ea : frameFirst (acceptAt code q) (readyFrame next) = none := by rw [hr]; rfl
      have step := eachStepChar_go_preserves_resume nfa wf p hp current next 0 (Nat.zero_le _) cov ea
      unfold Regex.VM.eachStepChar
      dsimp only at step ⊢
      obtain ⟨_, acc, first⟩ := step
      simp only [List.drop_zero] at first
      rw [← acceptAt_readyFrame, ← resumeFrame_readyFrame, show readyFrame next = [] from hr] at first
      have hc := Regex.Data.SparseSet.isEmpty_clear (s := current.states)
      rw [captureAnchoredWithEnd_go_preserves_resume nfa wf q _ _ _ hc]
      · rw [projectMatch_update, ← acc, ← option_assoc]
        have dominates {α : Type} (a b : Option α) (h : b.isSome → a.isSome) : (a <|> b) = a := by
          cases a <;> cases b <;> simp_all
        rw [dominates _ _ resume_some_of_accept]
        have eq := congrArg (fun a => a <|> projectMatch matched) first
        rw [option_assoc, consistent] at eq
        simpa [frameFirst] using eq
      · rw [projectMatch_update, ← acc]
        cases frameFirst (acceptAt code q) (readyFrame (Regex.VM.eachStepChar.go (HistoryStrategy s) nfa wf p hp current 0
          (Nat.zero_le _) next).2) <;> rfl
termination_by p

/-- The anchored PikeVM returns exactly the first leaf of the ordered
backtracker on its control graph, from any starting position. -/
theorem captureAnchoredWithEnd_eq_explore {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s) :
    let code := (fromNFA nfa).code
    (Regex.VM.captureAnchoredWithEnd (HistoryStrategy s) nfa wf p).map
        (fun x => (x.1, historySlots x.2)) =
      (explore code (budget code.size p []) nfa.start p [] (fun _ => none)).first := by
  let code := (fromNFA nfa).code
  let init : Regex.VM.SearchState (HistoryStrategy s) nfa := ⟨.empty, Vector.replicate nfa.size []⟩
  let start : εStack (HistoryStrategy s) nfa := [([], ⟨nfa.start, wf.start_lt⟩)]
  let out := εClosure (HistoryStrategy s) nfa wf p none init start
  have fresh : init.states.isEmpty := rfl
  have hr : readyFrame init = [] := by simp [readyFrame, frames_of_empty init fresh]
  have cov := FrontierCoverage.empty code p
  rw [← seenStates_of_empty fresh, ← hr] at cov
  have closure : ClosureFrameRun code p (seenStates init.states) none (readyFrame init)
      (projectStack start) (seenStates out.2.states) (out.1.map historySlots) (readyFrame out.2) :=
    epsilonClosure_projectsFrame nfa wf p none init start
  have accept := closure.accept_eq (by rw [hr]; rfl)
  obtain ⟨_, hv⟩ := closure.toBatch.preserves_resume cov
  have compat : (frameFirst (acceptAt code p) (readyFrame out.2) <|> projectMatch (out.1.map (p, ·))) =
      projectMatch (out.1.map (p, ·)) := by
    rw [accept]
    cases out.1 <;> rfl
  unfold Regex.VM.captureAnchoredWithEnd
  change projectMatch (Regex.VM.captureAnchoredWithEnd.go (HistoryStrategy s) nfa wf p
    (out.1.map (p, ·)) out.2 init) = _
  rw [captureAnchoredWithEnd_go_preserves_resume nfa wf p _ _ _ fresh compat, hv, hr]
  simp only [projectStack, start, List.map_cons, List.map_nil, frameFirst, firstThread]
  have absorbs (a b : Option (Pos s × Slots s)) (hb : b.isSome → a.isSome) : (a <|> b) = a := by
    cases a <;> cases b <;> simp_all
  have seenAccept : (projectMatch (out.1.map (p, ·))).isSome →
      (frameFirst (resumeFrame code p) (readyFrame out.2)).isSome := by
    intro hx
    apply resume_some_of_accept
    rw [accept]
    simpa [projectMatch] using hx
  have he := absorbs _ _ seenAccept
  rw [hv, hr] at he
  simpa [projectStack, start, frameFirst, firstThread, historySlots] using he

end Regex.Data.Expr.Ordered

end
