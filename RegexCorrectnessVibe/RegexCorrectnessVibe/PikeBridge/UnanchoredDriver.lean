module

import all Regex.VM.Basic
import all Regex.Data.SparseSet.Basic
public import RegexCorrectnessVibe.PikeBridge.Driver
import all RegexCorrectnessVibe.PikeBridge.Driver
import all RegexCorrectnessVibe.PikeBridge.Projection
import all RegexCorrectnessVibe.PikeBridge.Closure
public import RegexCorrectnessVibe.UnanchoredVM
import all RegexCorrectnessVibe.UnanchoredVM
public import RegexCorrectnessVibe.UnanchoredSpec

open String (Pos)
open Regex (NFA HistoryStrategy)
open Regex.VM (εStack εClosure)

@[expose]
public section

namespace Regex.Data.Expr.Ordered

private abbrev State {s : String} (nfa : NFA) := Regex.VM.SearchState (HistoryStrategy s) nfa

private def frontierFirst {s : String} {nfa : NFA} (p : Pos s) (st : @State s nfa) :=
  frameFirst (resumeFrame (fromNFA nfa).code p) (readyFrame st)

private def frontierAccept {s : String} {nfa : NFA} (p : Pos s) (st : @State s nfa) :=
  frameFirst (acceptAt (fromNFA nfa).code p) (readyFrame st)

private theorem scan {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) (ne : p ≠ s.endPos) (current next : @State s nfa) (empty : next.states.isEmpty) :
    let q := p.next ne
    let out := Regex.VM.eachStepChar (HistoryStrategy s) nfa wf p ne current next
    FrontierCoverage (fromNFA nfa).code q [] (seenStates out.2.states) (readyFrame out.2) ∧
    frontierAccept q out.2 = out.1.map (fun h => (q, historySlots h)) ∧
    (frontierFirst q out.2 <|> frontierAccept p current) = frontierFirst p current := by
  let code := (fromNFA nfa).code
  let q := p.next ne
  have frameEmpty : readyFrame next = [] := by simp [readyFrame, frames_of_empty next empty]
  have covered := FrontierCoverage.empty code q
  rw [← seenStates_of_empty empty, ← frameEmpty] at covered
  have noAccept : frameFirst (acceptAt code q) (readyFrame next) = none := by rw [frameEmpty]; rfl
  have step := eachStepChar_go_preserves_resume nfa wf p ne current next 0 (Nat.zero_le _) covered noAccept
  unfold Regex.VM.eachStepChar
  dsimp only at step ⊢
  obtain ⟨cov, acc, first⟩ := step
  simp only [List.drop_zero] at first
  rw [← acceptAt_readyFrame, ← resumeFrame_readyFrame, frameEmpty] at first
  exact ⟨cov, acc, first⟩

private theorem seed {s : String} (nfa : NFA) (wf : nfa.WellFormed) (q : Pos s)
    (st : @State s nfa)
    (cov : FrontierCoverage (fromNFA nfa).code q [] (seenStates st.states) (readyFrame st))
    (noAccept : frontierAccept q st = none) :
    let code := (fromNFA nfa).code
    let out := εClosure (HistoryStrategy s) nfa wf q none st [([], ⟨nfa.start, wf.start_lt⟩)]
    frontierAccept q out.2 = out.1.map (fun h => (q, historySlots h)) ∧
    frontierFirst q out.2 =
      (frontierFirst q st <|> (explore code (budget code.size q []) nfa.start q [] (fun _ => none)).first) := by
  let start : εStack (HistoryStrategy s) nfa := [([], ⟨nfa.start, wf.start_lt⟩)]
  have run := epsilonClosure_projectsFrame nfa wf q none st start
  have accepts := run.accept_eq noAccept
  obtain ⟨_, first⟩ := run.toBatch.preserves_resume cov
  refine ⟨?_, ?_⟩
  · simpa only [frontierAccept, start, Option.map_map, Function.comp_def] using accepts
  · simpa [frontierFirst, projectStack, start, firstThread, historySlots] using first

private theorem frontierFirst_or_accept {s : String} {nfa : NFA} (p : Pos s)
    (st : @State s nfa) : (frontierFirst p st <|> frontierAccept p st) = frontierFirst p st := by
  have h := @resume_some_of_accept s (fromNFA nfa).code p (readyFrame st)
  change (frontierAccept p st).isSome → (frontierFirst p st).isSome at h
  generalize hF : frontierFirst p st = f at h ⊢
  generalize hA : frontierAccept p st = a at h ⊢
  cases f <;> cases a <;> simp_all

private theorem frontierAtEnd {s : String} {nfa : NFA} (st : @State s nfa) :
    frontierFirst s.endPos st = frontierAccept s.endPos st := by
  have eq : resumeFrame (fromNFA nfa).code s.endPos = acceptAt (fromNFA nfa).code s.endPos := by
    funext t
    simp [resumeFrame, acceptAt]
  simp only [frontierFirst, frontierAccept, eq]

private theorem frontierEmpty {s : String} {nfa : NFA} (p : Pos s) (st : @State s nfa)
    (empty : st.states.isEmpty) : frontierFirst p st = none := by
  simp [frontierFirst, readyFrame, frames_of_empty st empty, frameFirst]

private def resultAt {s : String} (nfa : NFA) (p : Pos s) :=
  (firstAtOrAfter (fromNFA nfa).code nfa.start p).map Prod.snd

private def future {s : String} (nfa : NFA) (p : Pos s) :=
  if h : p = s.endPos then none else resultAt nfa (p.next h)

private theorem resultAt_eq {s : String} (nfa : NFA) (p : Pos s) :
    resultAt nfa p = (anchoredFirst (fromNFA nfa).code nfa.start p <|> future nfa p) := by
  unfold resultAt
  rw [firstAtOrAfter_eq]
  cases h : anchoredFirst (fromNFA nfa).code nfa.start p with
  | some a => rfl
  | none =>
    by_cases e : p = s.endPos <;> simp [future, resultAt, e]

private theorem absorbRight {α : Type} (a b : Option α) (h : a.isSome) : (a <|> b) = a := by
  cases a <;> simp_all

/-- The result of the current frontier precedes the saved candidate, which
precedes all starts not yet inserted. No thread needs to carry its origin. -/
private theorem unanchoredGo {s : String} (nfa : NFA) (wf : nfa.WellFormed) (p : Pos s)
    (matched : Option (Pos s × (HistoryStrategy s).Update))
    (current next : @State s nfa) (fresh : next.states.isEmpty)
    (consistent : (frontierAccept p current <|> projectMatch matched) = projectMatch matched) :
    projectMatch (Regex.VM.captureNextWithEnd.go (HistoryStrategy s) nfa wf p matched current next) =
      ((frontierFirst p current <|> projectMatch matched) <|> future nfa p) := by
  rw [Regex.VM.captureNextWithEnd.go]
  by_cases hp : p = s.endPos
  · subst p
    simp [future, frontierAtEnd, consistent]
  · rw [dite_eq_right hp]
    by_cases stop : current.states.isEmpty && matched.isSome
    · rw [ite_eq_left stop, frontierEmpty _ _ (Bool.and_eq_true_iff.mp stop).1]
      exact (absorbRight _ _ (by simpa [projectMatch] using (Bool.and_eq_true_iff.mp stop).2)).symm
    · rw [ite_eq_right stop]
      let q := p.next hp
      let stepped := Regex.VM.eachStepChar (HistoryStrategy s) nfa wf p hp current next
      let newMatch := stepped.1.map (q, ·) <|> matched
      have cleared := Regex.Data.SparseSet.isEmpty_clear (s := current.states)
      obtain ⟨cov, accept, first⟩ := scan nfa wf p hp current next fresh
      change FrontierCoverage (fromNFA nfa).code q [] (seenStates stepped.2.states)
        (readyFrame stepped.2) at cov
      change frontierAccept q stepped.2 = stepped.1.map (fun h => (q, historySlots h)) at accept
      change (frontierFirst q stepped.2 <|> frontierAccept p current) = frontierFirst p current at first
      have hm : projectMatch newMatch = (frontierAccept q stepped.2 <|> projectMatch matched) := by
        unfold newMatch
        rw [projectMatch_update, ← accept]
      have preserve : (frontierFirst q stepped.2 <|> projectMatch matched) =
          (frontierFirst p current <|> projectMatch matched) := by
        rw [← first, option_assoc, consistent]
      have futureEq : future nfa p = resultAt nfa q := by simp [future, hp, q]
      change projectMatch (if newMatch.isNone then _ else _) = _
      cases hn : newMatch with
      | some m =>
        rw [ite_eq_right (by simp)]
        rw [unanchoredGo nfa wf q newMatch _ _ cleared (by rw [hm]; cases frontierAccept q stepped.2 <;> rfl)]
        rw [hm, ← option_assoc, frontierFirst_or_accept, preserve]
        have ok : (frontierFirst p current <|> projectMatch matched).isSome := by
          rw [← preserve]
          have hs : (frontierAccept q stepped.2 <|> projectMatch matched).isSome := by
            rw [← hm, hn]; rfl
          rw [← frontierFirst_or_accept q stepped.2, option_assoc]
          cases frontierFirst q stepped.2 <;> simp_all
        rw [absorbRight _ _ ok, absorbRight _ _ ok]
      | none =>
        rw [ite_eq_left (by simp)]
        have absent : frontierAccept q stepped.2 = none ∧ projectMatch matched = none := by
          have hz : (frontierAccept q stepped.2 <|> projectMatch matched) = none := by rw [← hm, hn]; rfl
          generalize frontierAccept q stepped.2 = a at hz ⊢
          generalize projectMatch matched = b at hz ⊢
          cases a <;> cases b <;> simp_all
        obtain ⟨acc, extend⟩ := seed nfa wf q stepped.2 cov absent.1
        let out := εClosure (HistoryStrategy s) nfa wf q none stepped.2 [([], ⟨nfa.start, wf.start_lt⟩)]
        have saved : frontierAccept q out.2 = projectMatch (out.1.map (q, ·)) := by
          rw [acc]; cases out.1 <;> rfl
        change projectMatch (Regex.VM.captureNextWithEnd.go (HistoryStrategy s) nfa wf q
          (out.1.map (q, ·)) out.2 ⟨current.states.clear, current.updates⟩) = _
        rw [unanchoredGo nfa wf q (out.1.map (q, ·)) out.2 _ cleared (by rw [saved]; cases projectMatch _ <;> rfl)]
        rw [← saved, frontierFirst_or_accept, extend, ← anchoredFirst, option_assoc, ← resultAt_eq,
          ← preserve, absent.2, futureEq]
        cases frontierFirst q stepped.2 <;> rfl
termination_by p

/-- One unanchored run returns the endpoint and all capture slots of the first
successful anchored DFS, in increasing order of start positions. -/
theorem captureNextWithEnd_eq_firstAtOrAfter {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) :
    (Regex.VM.captureNextWithEnd (HistoryStrategy s) nfa wf p).map
        (fun (q, h) => (q, historySlots h)) =
      (firstAtOrAfter (fromNFA nfa).code nfa.start p).map Prod.snd := by
  let init : @State s nfa := ⟨.empty, Vector.replicate nfa.size []⟩
  let out := εClosure (HistoryStrategy s) nfa wf p none init [([], ⟨nfa.start, wf.start_lt⟩)]
  have empty : init.states.isEmpty := rfl
  have hr : readyFrame init = [] := by simp [readyFrame, frames_of_empty init empty]
  have cov := FrontierCoverage.empty (fromNFA nfa).code p
  rw [← seenStates_of_empty empty, ← hr] at cov
  have noAccept : frontierAccept p init = none := by simp [frontierAccept, hr, frameFirst]
  obtain ⟨acc, first⟩ := seed nfa wf p init cov noAccept
  have saved : frontierAccept p out.2 = projectMatch (out.1.map (p, ·)) := by
    rw [acc]; cases out.1 <;> rfl
  change projectMatch (Regex.VM.captureNextWithEnd.go (HistoryStrategy s) nfa wf p
    (out.1.map (p, ·)) out.2 init) = resultAt nfa p
  rw [unanchoredGo nfa wf p _ _ _ empty (by rw [saved]; cases projectMatch _ <;> rfl),
    ← saved, frontierFirst_or_accept, first, frontierEmpty _ _ empty, ← anchoredFirst, resultAt_eq]
  rfl

/-- The unmodified production search returns the winning ordered capture
slots, even when an arbitrary NFA does not record its match boundaries. -/
theorem captureNext_eq_firstAtOrAfter_slots {s : String} (nfa : NFA) (wf : nfa.WellFormed)
    (p : Pos s) :
    (Regex.VM.captureNext (HistoryStrategy s) nfa wf p).map historySlots =
      (firstAtOrAfter (fromNFA nfa).code nfa.start p).map (fun (_, _, slots) => slots) := by
  have eq := congrArg (Option.map (Prod.snd : Pos s × Slots s → Slots s))
    (captureNextWithEnd_eq_firstAtOrAfter nfa wf p)
  rw [← Regex.VM.captureNextWithEnd_erase]
  simpa only [Option.map_map, Function.comp_def] using eq

end Regex.Data.Expr.Ordered

end
