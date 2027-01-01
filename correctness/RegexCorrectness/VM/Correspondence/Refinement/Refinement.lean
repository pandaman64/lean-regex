module

import all RegexCorrectness.VM.EpsilonClosure.Basic
import all RegexCorrectness.VM.CharStep.Basic
import all RegexCorrectness.VM.Search.Basic
import all RegexCorrectness.Strategy.Materialize.Basic
import RegexCorrectness.Strategy.Materialize.Lemmas

open Regex.Data (SparseSet)
open Regex (NFA)
open Regex.Strategy (materializeUpdates)
open String (Pos)

/-
The correctness proofs use the refined versions of the VM functions to track all updates to the
capture groups while the actual implementation tracks only the last update per capture group.

This files estabilishes the correspondence between the refined and actual VM functions.
-/
namespace Regex.VM

variable {s : String} {nfa : NFA} {wf : nfa.WellFormed} {bufferSize : Nat} {pos : Pos s} {ne : pos ≠ s.endPos}
  {matchedH : Option (List (Nat × Pos s))} {matchedB : Option (Buffer s bufferSize)}
  {nextH : SearchState (HistoryStrategy s) nfa} {nextB : SearchState (BufferStrategy s bufferSize) nfa}
  {stackH : εStack (HistoryStrategy s) nfa} {stackB : εStack (BufferStrategy s bufferSize) nfa}

def SearchState.materialize (stateH : SearchState (HistoryStrategy s) nfa) : SearchState (BufferStrategy s bufferSize) nfa :=
  ⟨stateH.states, stateH.updates.map (materializeUpdates bufferSize)⟩

@[simp]
theorem SearchState.materialize_states {stateH : SearchState (HistoryStrategy s) nfa} :
  (stateH.materialize (bufferSize := bufferSize)).states = stateH.states := rfl

def εStack.materialize (stackH : εStack (HistoryStrategy s) nfa) : εStack (BufferStrategy s bufferSize) nfa :=
  stackH.map (fun (update, state) => (materializeUpdates bufferSize update, state))

@[simp]
theorem εStack.materialize.nil : εStack.materialize [] = ([] : εStack (BufferStrategy s bufferSize) nfa) := rfl

@[simp]
theorem εStack.materialize.cons {entry} :
  εStack.materialize (entry :: stackH) = (materializeUpdates bufferSize entry.1, entry.2) :: εStack.materialize stackH := rfl

def materializeResult (resultH : Option (HistoryStrategy s).Update × SearchState (HistoryStrategy s) nfa) : Option (BufferStrategy s bufferSize).Update × SearchState (BufferStrategy s bufferSize) nfa :=
  ⟨resultH.1.map (materializeUpdates bufferSize), resultH.2.materialize⟩

theorem εClosure.pushNext.refines {state : Fin nfa.size} {update} {buffer} (wf : nfa.WellFormed)
  (h₁ : materializeUpdates bufferSize update = buffer) (h₂ : εStack.materialize stackH = stackB) :
  εStack.materialize (pushNext (HistoryStrategy s) nfa pos nfa[state] (wf.inBounds' state state.isLt rfl) update stackH)
    = (pushNext (BufferStrategy s bufferSize) nfa pos nfa[state] (wf.inBounds' state state.isLt rfl) buffer stackB) := by
  cases nfa[state], wf.inBounds' state state.isLt rfl, update, stackH using pushNext.fun_cases' (HistoryStrategy s) nfa pos with
  | epsilon _ _ state' inBounds =>
    simp only [pushNext.epsilon rfl, εStack.materialize.cons, h₁, h₂, BufferStrategy.update_def]
  | split _ _ state₁ state₂ inBounds =>
    simp only [pushNext.split rfl, εStack.materialize.cons, h₁, h₂, BufferStrategy.update_def]
  | save _ _ offset state' inBounds =>
    simp only [pushNext.save rfl, εStack.materialize.cons]
    simp [h₁, h₂]
  | anchor_pos _ _ a state' inBounds ht =>
    simp only [pushNext.anchor_pos rfl ht, εStack.materialize.cons, h₁, h₂, BufferStrategy.update_def]
  | anchor_neg _ _ a state' inBounds ht => simp [pushNext.anchor_neg rfl ht, h₂]
  | done => simp [pushNext.done, h₂]
  | fail => simp [pushNext.fail, h₂]
  | char => simp [pushNext.char rfl, h₂]
  | sparse => simp [pushNext.sparse rfl, h₂]

theorem εClosure.refines (resultB resultH)
  (h : εClosure (BufferStrategy s bufferSize) nfa wf pos matchedB nextB stackB = resultB)
  (h' : εClosure (HistoryStrategy s) nfa wf pos matchedH nextH stackH = resultH)
  (refMatched : matchedH.map (materializeUpdates bufferSize) = matchedB)
  (refState : nextH.materialize = nextB)
  (refStack : stackH.materialize = stackB) :
  materializeResult resultH = resultB := by
  induction matchedH, nextH, stackH using εClosure.induct' (HistoryStrategy s) nfa wf pos generalizing matchedB nextB stackB resultB resultH with
  | base matchedH nextH =>
    simp [εStack.materialize] at refStack
    subst stackB
    simp [εClosure.base] at h'
    subst h'
    -- h : εClosure (BufferStrategy...) ... [] = resultB, hbase gives εClosure [] = (matched, next)
    have hbase : εClosure (BufferStrategy s bufferSize) nfa wf pos matchedB nextB [] = (matchedB, nextB) := εClosure.base
    have hresB : resultB = (matchedB, nextB) := h.symm.trans hbase
    subst hresB
    simp [materializeResult, refState, refMatched]
  | visited matched' next' update state' stack' mem ih =>
    simp only [εStack.materialize.cons] at refStack
    subst stackB
    rw [εClosure.visited mem] at h'
    -- `rw` is no longer be able to find the pattern in v4.29.0.
    -- For some reason, just restating the theorem works (the statement is a verbatim copy from the tactic state!)
    have h : Regex.VM.εClosure (BufferStrategy s bufferSize) nfa wf pos matchedB nextB ((materializeUpdates bufferSize update, state') :: stack'.materialize) = resultB :=
      h
    rw [εClosure.visited (refState ▸ mem)] at h
    exact ih resultB resultH h h' refMatched refState rfl
  | not_visited matched' next' update state' stack' mem node =>
    rename_i matched'' states'' updates'' ih
    simp only [εStack.materialize.cons] at refStack
    subst stackB
    rw [εClosure.not_visited mem] at h'
    -- `rw` is no longer be able to find the pattern in v4.29.0.
    -- For some reason, just restating the theorem works (the statement is a verbatim copy from the tactic state!)
    have h : Regex.VM.εClosure (BufferStrategy s bufferSize) nfa wf pos matchedB nextB ((materializeUpdates bufferSize update, state') :: stack'.materialize) = resultB :=
      h
    rw [εClosure.not_visited (refState ▸ mem)] at h
    refine ih resultB resultH h h' ?_ ?_ ?_
    . dsimp [matched'', node]
      split
      next =>
        clear ih h h'
        cases matched' <;> simp [←refMatched]
      next =>
        clear ih h h'
        simp [←refMatched]
    . simp [SearchState.materialize] at refState
      simp [SearchState.materialize, states'', ← refState, updates'', node]
      split
      · grind only [HistoryStrategy.update_def, Vector.map_set]
      · grind only
    . exact pushNext.refines wf rfl rfl

theorem stepChar.refines {currentUpdatesH currentUpdatesB state} (resultB resultH)
  (h : stepChar (BufferStrategy s bufferSize) nfa wf pos ne currentUpdatesB nextB state = resultB)
  (h' : stepChar (HistoryStrategy s) nfa wf pos ne currentUpdatesH nextH state = resultH)
  (refUpdates : currentUpdatesH.map (materializeUpdates bufferSize) = currentUpdatesB)
  (refState : nextH.materialize = nextB) :
  materializeResult resultH = resultB := by
  simp [stepChar] at h h'
  split at h'
  next state' hn =>
    simp [hn] at h
    have refStack : εStack.materialize [(currentUpdatesH[state], state')] = [(currentUpdatesB[state], state')] := by
      have h_eq : (currentUpdatesH.map (materializeUpdates bufferSize))[state] = currentUpdatesB[state] :=
        congrArg (fun v => v[state]) refUpdates
      simp at h_eq
      exact congrArg (fun x => [(x, state')]) h_eq
    exact εClosure.refines resultB resultH h h' rfl refState refStack
  next hn =>
    simp [hn] at h
    rw [←h', ←h]
    simp [materializeResult, refState]

theorem eachStepChar.go.refines {currentH currentB i hleB hleH} (resultB resultH)
  (h : eachStepChar.go (BufferStrategy s bufferSize) nfa wf pos ne currentB i hleB nextB = resultB)
  (h' : eachStepChar.go (HistoryStrategy s) nfa wf pos ne currentH i hleH nextH = resultH)
  (refCurrent : currentH.materialize = currentB)
  (refNext : nextH.materialize = nextB) :
  materializeResult resultH = resultB := by
  induction i, hleH, nextH using eachStepChar.go.induct' (HistoryStrategy s) nfa wf pos ne generalizing currentB nextB resultB resultH with
  | base nextH =>
    simp at h'
    simp [←refCurrent] at h
    have eqi : currentH.states.count = (currentH.materialize (bufferSize := bufferSize)).states.count := by
      simp
    simp +instances [←h', ←h, eqi, ←refNext, materializeResult, HistoryStrategy.update_def]
  | done i hltH nextH hnH =>
    have hltB : i < currentB.states.count := by
      simpa [←refCurrent] using hltH
    have hnB : nfa[currentB.states[i]] = .done := by
      simpa [←refCurrent] using hnH
    simp [eachStepChar.go_done hltH hnH] at h'
    simp [eachStepChar.go_done hltB hnB] at h
    simp +instances [←h', ←h, ←refNext, materializeResult, HistoryStrategy.update_def]
  | found i hltH nextH hnH matchedH nextH' hstepH isSomeH =>
    have hltB : i < currentB.states.count := by
      simpa [←refCurrent] using hltH
    have hnB : nfa[currentB.states[i]] ≠ .done := by
      simpa [←refCurrent] using hnH
    have eqState : currentB.states[i] = currentH.states[i] := by
      simp [←refCurrent]
    have refUpdates : Vector.map (materializeUpdates bufferSize) currentH.updates = currentB.updates := by
      simp [←refCurrent, SearchState.materialize]

    let (eq := hstepB) (matchedB, nextB') := stepChar (BufferStrategy s bufferSize) nfa wf pos ne currentB.updates nextB currentB.states[i]
    have refResult := stepChar.refines (matchedB, nextB') (matchedH, nextH') hstepB (eqState ▸ hstepH) refUpdates refNext
    simp [materializeResult] at refResult

    have isSomeB : matchedB.isSome := by
      simpa [←refResult.1, HistoryStrategy.update_def] using isSomeH

    simp [eachStepChar.go_found hltH hnH hstepH isSomeH] at h'
    simp [eachStepChar.go_found hltB hnB hstepB isSomeB] at h
    simpa [←h', ←h, materializeResult] using refResult
  | not_found i hltH nextH hnH matchedH nextH' hstepH isSomeH ih =>
    have hltB : i < currentB.states.count := by
      simpa [←refCurrent] using hltH
    have hnB : nfa[currentB.states[i]] ≠ .done := by
      simpa [←refCurrent] using hnH
    have eqState : currentB.states[i] = currentH.states[i] := by
      simp [←refCurrent]
    have refUpdates : Vector.map (materializeUpdates bufferSize) currentH.updates = currentB.updates := by
      simp [←refCurrent, SearchState.materialize]

    let (eq := hstepB) (matchedB, nextB') := stepChar (BufferStrategy s bufferSize) nfa wf pos ne currentB.updates nextB currentB.states[i]
    have refResult := stepChar.refines (matchedB, nextB') (matchedH, nextH') hstepB (eqState ▸ hstepH) refUpdates refNext
    simp [materializeResult] at refResult

    have isSomeB : ¬matchedB.isSome := by
      simpa [←refResult.1, HistoryStrategy.update_def] using isSomeH

    simp [eachStepChar.go_not_found hltH hnH hstepH isSomeH] at h'
    simp [eachStepChar.go_not_found hltB hnB hstepB isSomeB] at h
    exact ih resultB resultH h h' refCurrent refResult.2

theorem eachStepChar.refines {currentH currentB} (resultB resultH)
  (h : eachStepChar (BufferStrategy s bufferSize) nfa wf pos ne currentB nextB = resultB)
  (h' : eachStepChar (HistoryStrategy s) nfa wf pos ne currentH nextH = resultH)
  (refCurrent : currentH.materialize = currentB)
  (refNext : nextH.materialize = nextB) :
  materializeResult resultH = resultB :=
  eachStepChar.go.refines resultB resultH h h' refCurrent refNext

theorem captureNext.go.refines {currentH currentB resultB resultH}
  (h : captureNext.go (BufferStrategy s bufferSize) nfa wf pos matchedB currentB nextB = resultB)
  (h' : captureNext.go (HistoryStrategy s) nfa wf pos matchedH currentH nextH = resultH)
  (refMatched : matchedH.map (materializeUpdates bufferSize) = matchedB)
  (refCurrent : currentH.materialize = currentB)
  (refNext : nextH.materialize = nextB) :
  resultH.map (materializeUpdates bufferSize) = resultB := by
  induction pos, matchedH, currentH, nextH using captureNext.go.induct' (HistoryStrategy s) nfa wf generalizing matchedB currentB nextB resultB resultH with
  | not_found matched' current' next' =>
    rw [captureNext.go_not_found] at h'
    rw [captureNext.go_not_found] at h
    simp [←h', ←h, refMatched]
  | found pos matchedH currentH nextH atEnd isEmptyH isSomeH =>
    have isEmptyB : currentB.states.isEmpty := by
      simpa [←refCurrent] using isEmptyH
    have isSomeB : matchedB.isSome := by
      simpa [←refMatched, HistoryStrategy.update_def] using isSomeH
    rw [captureNext.go_found atEnd isEmptyH isSomeH] at h'
    rw [captureNext.go_found atEnd isEmptyB isSomeB] at h
    simp [←h', ←h, refMatched]
  | ind_not_found pos matchedH currentH nextH ne steppedH expandedH isNoneH₁ =>
    rename_i isNoneH₂ ih
    let steppedB := eachStepChar (BufferStrategy s bufferSize) nfa wf pos ne currentB nextB
    let expandedB := εClosure (BufferStrategy s bufferSize) nfa wf (pos.next ne) .none steppedB.2 [(Buffer.empty, ⟨nfa.start, wf.start_lt⟩)]

    have refStepped := eachStepChar.refines steppedB steppedH rfl rfl refCurrent refNext
    have refExpanded := εClosure.refines expandedB expandedH rfl rfl rfl (by simp [←refStepped, materializeResult]) rfl
    have isNoneB₁ : matchedB = .none := by
      simpa [←refMatched, HistoryStrategy.update_def] using isNoneH₁
    have isNoneB₂ : steppedB.1 = .none := by
      simpa [←refStepped, materializeResult, HistoryStrategy.update_def] using isNoneH₂

    rw [captureNext.go_ind_not_found steppedH expandedH rfl rfl isNoneH₁ isNoneH₂] at h'
    rw [captureNext.go_ind_not_found steppedB expandedB rfl rfl isNoneB₁ isNoneB₂] at h
    exact ih h h' (by simp [←refExpanded, materializeResult]) (by simp [←refExpanded, materializeResult]) (by simp [SearchState.materialize, ←refCurrent])
  | ind_found pos matchedH currentH nextH ne steppedH hempH isSomeH =>
    rename_i ih
    let steppedB : Option (Buffer s bufferSize) × SearchState (BufferStrategy s bufferSize) nfa :=
      eachStepChar (BufferStrategy s bufferSize) nfa wf pos ne currentB nextB

    have refStepped := eachStepChar.refines steppedB steppedH rfl rfl refCurrent refNext
    have refMatched' :  (steppedH.1 <|> matchedH).map (materializeUpdates bufferSize) = (steppedB.1 <|> matchedB) := by
      simp +instances [←refStepped, ←refMatched, materializeResult, Option.map_or, HistoryStrategy.update_def]

    have hempB (h : matchedB.isSome) : ¬currentB.states.isEmpty := by
      simp [←refMatched] at h
      exact refCurrent ▸ hempH h
    have isSomeB : matchedB.isSome ∨ steppedB.1.isSome := by
      simpa [←refMatched, ←refStepped, materializeResult, HistoryStrategy.update_def] using isSomeH

    rw [captureNext.go_ind_found steppedH rfl hempH isSomeH] at h'
    rw [captureNext.go_ind_found steppedB rfl hempB isSomeB] at h
    exact ih h h' refMatched' (by simp [←refStepped, materializeResult]) (by simp [SearchState.materialize, ←refCurrent])

theorem captureNext.refines :
  (captureNext (HistoryStrategy s) nfa wf pos).map (materializeUpdates bufferSize) = (captureNext (BufferStrategy s bufferSize) nfa wf pos) := by
  let expandedH := εClosure (HistoryStrategy s) nfa wf pos .none ⟨.empty, Vector.replicate nfa.size []⟩ [([], ⟨nfa.start, wf.start_lt⟩)]
  let expandedB := εClosure (BufferStrategy s bufferSize) nfa wf pos .none ⟨.empty, Vector.replicate nfa.size Buffer.empty⟩ [(Buffer.empty, ⟨nfa.start, wf.start_lt⟩)]
  have refExpanded := εClosure.refines expandedB expandedH rfl rfl rfl (by simp +instances [SearchState.materialize, Buffer.empty, HistoryStrategy.update_def]) rfl

  show (captureNext.go (HistoryStrategy s) nfa wf pos expandedH.1 expandedH.2 ⟨.empty, Vector.replicate nfa.size []⟩).map (materializeUpdates bufferSize) =
    captureNext.go (BufferStrategy s bufferSize) nfa wf pos expandedB.1 expandedB.2 ⟨.empty, Vector.replicate nfa.size Buffer.empty⟩
  exact captureNext.go.refines rfl rfl
    (by simp [←refExpanded, materializeResult])
    (by simp [←refExpanded, materializeResult])
    (by simp [SearchState.materialize, Buffer.empty, HistoryStrategy.update_def])

end Regex.VM
