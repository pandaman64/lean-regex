import Regex
import Regex.Syntax.Parser
import RegexCorrectness.Ordered

open Regex.Data
open Regex.NFA.Semantics.Backtracking

private abbrev Span := Nat × Nat
private abbrev Observation := Option (Nat × List (Option Span))

private def observeSlots {s : String} (result : Option (s.Pos × Slots s))
    (tags : List Nat) : Observation := do
  let (q, slots) ← result
  pure (q.offset.byteIdx, tags.map fun tag => do
    let a ← slots (2 * tag)
    let b ← slots (2 * tag + 1)
    pure (a.offset.byteIdx, b.offset.byteIdx))

private def anchoredVM {s : String} (e : Expr) (p : s.Pos) : Option (s.Pos × Slots s) :=
  (Regex.VM.captureAnchoredWithEnd (Regex.HistoryStrategy s) (Regex.NFA.compile e)
    Regex.NFA.compile_wf p).map fun (q, history) => (q, historySlots history)

private def expectAnchored (pattern hay : String) (expected : Observation) : IO Unit := do
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError s!"failed to parse regression pattern {pattern}")
  let nfa := Regex.NFA.compile e
  let tags := List.range ((nfa.maxTag + 1) / 2)
  let spec := observeSlots (firstAt nfa.nodes nfa.start hay.startPos) tags
  let vm := observeSlots (anchoredVM e hay.startPos) tags
  unless spec == expected && vm == expected && observeLean e hay.startPos tags == expected do
    throw (IO.userError s!"{pattern} on {repr hay}: expected {repr expected}; spec {repr spec}; VM {repr vm}")

#eval show IO Unit from do
  expectAnchored "()*" "" (some (0, [some (0, 0), some (0, 0)]))
  expectAnchored "()*?" "" (some (0, [some (0, 0), none]))
  expectAnchored "^(|a)*b$" "ab" (some (2, [some (0, 2), some (0, 1)]))
  expectAnchored "^(a|$)*$" "a" (some (1, [some (0, 1), some (0, 1)]))
  expectAnchored "^(a|$)+$" "a" (some (1, [some (0, 1), some (0, 1)]))
  expectAnchored "((a)|b)*" "ab" (some (2, [some (0, 2), some (1, 2), some (0, 1)]))
  expectAnchored "((|é)*)*b" "éb" (some (3, [some (0, 3), some (0, 2), some (0, 2)]))
  expectAnchored "(((b|(a*?)))+)*" "ba"
    (some (2, [some (0, 2), some (0, 2), some (1, 2), some (1, 2), some (1, 2)]))
  expectAnchored "^(a|$)(a|$)*$" "a" (some (1, [some (0, 1), some (0, 1), some (1, 1)]))
  expectAnchored "^(a|$){2,}$" "a" (some (1, [some (0, 1), some (1, 1)]))
  expectAnchored "()+" "" (some (0, [some (0, 0), some (0, 0)]))
  expectAnchored "a+?" "aa" (some (1, [some (0, 1)]))
  expectAnchored "^(|a){2,}?b$" "ab" (some (2, [some (0, 2), some (0, 1)]))
  expectAnchored "^(?i:(a){2})(b)?$" "AaB" none
  expectAnchored "^(?i:(a){2})(b)?$" "Aab"
    (some (3, [some (0, 3), some (0, 2), some (1, 2), some (2, 3)]))
  expectAnchored "(a){0,2}?" "aa" (some (0, [some (0, 0), none]))
  expectAnchored "((a?)){2,}?b" "ab" (some (2, [some (0, 2), some (1, 1), some (1, 1)]))
  expectAnchored "(é){0,2}?b" "ééb" (some (5, [some (0, 5), some (2, 4)]))
  expectAnchored "((a)|b){0,2}" "ab" (some (2, [some (0, 2), some (1, 2), some (0, 1)]))

private def expectUnanchored (pattern hay : String) (expected : Observation)
    (atEnd : Bool := false) : IO Unit := do
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError s!"failed to parse unanchored regression pattern {pattern}")
  let p := if atEnd then hay.endPos else hay.startPos
  let nfa := Regex.NFA.compile e
  let wf := Regex.NFA.compile_wf (e := e)
  let vm : Option (String.Pos hay × List (Nat × String.Pos hay)) :=
    Regex.VM.captureNextWithEnd (Regex.HistoryStrategy hay) nfa wf p
  let tags := List.range ((nfa.maxTag + 1) / 2)
  let actual := observeSlots (vm.map (fun (q, h) => (q, historySlots h))) tags
  let spec := firstAtOrAfter nfa.nodes nfa.start p
  let specified := observeSlots (spec.map Prod.snd) tags
  unless actual == expected && specified == expected do
    throw (IO.userError s!"unanchored {pattern} on {repr hay}: expected {repr expected}; VM {repr actual}; spec {repr specified}")
  unless spec.map (fun (a, _) => a.offset.byteIdx) == (expected >>= fun (_, groups) =>
      (groups.head? >>= id).map Prod.fst) do
    throw (IO.userError "unanchored spec chose the wrong start")
  let history := Regex.VM.captureNext (Regex.HistoryStrategy hay) nfa wf p
  unless (vm.map (fun (_, h) => h.map fun (k, q) => (k, q.offset.byteIdx))) ==
      history.map (fun h => h.map fun (k, q) => (k, q.offset.byteIdx)) do
    throw (IO.userError "unanchored endpoint driver changed the production history")
  let backtracker := Regex.Backtracker.captureNext (Regex.HistoryStrategy hay) nfa wf p
  let project := fun (slots : Slots hay) => (List.range (nfa.maxTag + 1)).map fun i =>
    (slots i).map (fun (q : hay.Pos) => q.offset.byteIdx)
  unless backtracker.map (fun h => project (historySlots h)) ==
      spec.map (fun (_, _, slots) => project slots) do
    throw (IO.userError s!"bounded backtracker disagrees with ordered DFS: {pattern} on {repr hay}")

#eval show IO Unit from do
  -- The later b succeeds first, but the earlier start is still viable.
  expectUnanchored "(ab*c)|(b)" "abbc" (some (4, [some (0, 4), some (0, 4), none]))
  -- Conversely keep the later candidate if the earlier continuation fails.
  expectUnanchored "(ab*c)|(b)" "abbx" (some (2, [some (1, 2), none, some (1, 2)]))
  -- A previously accepted empty match survives a later failure.
  expectUnanchored "ab|()" "ac" (some (0, [some (0, 0), some (0, 0)]))
  -- EOF can itself be the first successful start, including at an initial EOF.
  expectUnanchored "$" "猫" (some (3, [some (3, 3)]))
  expectUnanchored "$" "猫" (some (3, [some (3, 3)])) true
  expectUnanchored "(b)" "éb" (some (3, [some (2, 3), some (2, 3)]))
  expectUnanchored "(b)" "é" none

private def expectPublicCapture (pattern hay : String)
    (expected : Option (List (Option (Nat × Nat)))) : IO Unit := do
  let .ok re := Regex.parse pattern
    | throw (IO.userError s!"failed to parse public capture regression {pattern}")
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError s!"failed to parse Expr for public capture regression {pattern}")
  let spec := Regex.Data.Expr.Ordered.firstAtOrAfter e hay.startPos
  let projected : Option (Regex.CapturedGroups hay) := spec.map fun (_, _, writes) =>
    ⟨(Regex.Strategy.slotsBuffer (re.maxTag + 1) (historySlots writes)).toArray⟩
  let offsets := fun (r : Option (Regex.CapturedGroups hay)) =>
    r.map fun g => g.buffer.map (fun p => p.offset.byteIdx)
  for useBacktracker in [false, true] do
    let groups := { re with useBacktracker }.capture hay
    let spans := groups.map fun g => g.toArray.toList.map fun opt =>
      opt.map fun slice => (slice.startInclusive.offset.byteIdx, slice.endExclusive.offset.byteIdx)
    unless offsets groups == offsets projected && spans == expected do
      throw (IO.userError s!"public capture {pattern} on {repr hay} (backtracker={useBacktracker}): expected {repr expected}; got {repr spans}")

#eval show IO Unit from do
  expectPublicCapture "(b)" "猫éb" (some [some (5, 6), some (5, 6)])
  expectPublicCapture "(ab*c)|(b)" "abbc" (some [some (0, 4), some (0, 4), none])
  expectPublicCapture "(ab*c)|(b)" "abbx" (some [some (1, 2), none, some (1, 2)])
  expectPublicCapture "($)|(b)" "猫" (some [some (3, 3), some (3, 3), none])
  expectPublicCapture "(b)" "猫" none
  expectPublicCapture "(a|aa)" "aa" (some [some (0, 1), some (0, 1)])
  expectPublicCapture "(a)?" "" (some [some (0, 0), none])
  expectPublicCapture "(a*)" "" (some [some (0, 0), some (0, 0)])

private def expectOrderedAll (pattern hay : String) (expected : Array (Nat × Nat)) : IO Unit := do
  let .ok re := Regex.parse pattern | throw (IO.userError s!"invalid regex {pattern}")
  let .ok e := Regex.Syntax.Parser.parse pattern | throw (IO.userError s!"invalid Expr {pattern}")
  let hits := (Regex.Data.Expr.Ordered.all e hay.startPosPlusOne).toArray
  let slices := hits.map Regex.Data.Expr.Ordered.SearchHit.toSlice
  let spans := fun (ss : Array String.Slice) =>
    ss.map fun slice => (slice.startInclusive.offset.byteIdx, slice.endExclusive.offset.byteIdx)
  unless spans slices == expected do
    throw (IO.userError s!"ordered iteration {pattern} on {repr hay}: expected {expected}, got {spans slices}")
  for useBacktracker in [false, true] do
    let engine := { re with useBacktracker }
    let groups := hits.map (Regex.Data.Expr.Ordered.SearchHit.toCapturedGroups (re.maxTag + 1))
    unless spans (engine.findAll hay) == expected && engine.captureAll hay == groups do
      throw (IO.userError s!"public iteration {pattern} on {repr hay} (backtracker={useBacktracker}) disagrees with Expr")

#eval show IO Unit from do
  -- A zero-width match beyond the search cursor is returned again at that cursor.
  expectOrderedAll "($)" "猫" #[(3, 3), (3, 3)]
  expectOrderedAll "($)" "" #[(0, 0)]
  expectOrderedAll "(a*)" "ba" #[(0, 0), (1, 2), (2, 2)]
  expectOrderedAll "(a)|(猫)" "猫a" #[(0, 3), (3, 4)]
  expectOrderedAll "(b)" "猫" #[]

-- The scan begins inside the haystack, but a word boundary still sees its left context.
#eval show IO Unit from do
  let hay := "éxa a"
  let some p := hay.pos? ⟨3⟩ | throw (IO.userError "invalid test start")
  let re := re! "\\b(a)"
  let result := firstAtOrAfter re.nfa.nodes re.nfa.start p
  let vm := Regex.VM.captureNextBuf re.nfa re.wf (re.maxTag + 1) p
  let projected := result.map fun (_, _, slots) => Regex.Strategy.slotsBuffer (re.maxTag + 1) slots
  unless decide (vm = projected) && result.map (fun (a, _, _) => a.offset.byteIdx) == some 5 do
    throw (IO.userError "unanchored search lost the original left context")

private def starts (s : String) : List s.Pos := go s.startPos where
  go (p : s.Pos) : List s.Pos :=
    p :: if h : p = s.endPos then [] else go (p.next h)
  termination_by p

-- Bounded differential coverage across alternation orders, two levels of
-- greedy/lazy quantification, continuation failure, and every UTF-8 boundary.
/-- info: 85536 anchored observations agree (all slots of the production NFA) -/
#guard_msgs in
#eval show IO Unit from do
  let atoms := ["", "a", "b", "é", "^", "$", "()", "(a?)", "(a*?)", "(|a)", "(a|)"]
  let bodies := atoms ++ (atoms.flatMap fun l => atoms.map fun r => s!"({l}|{r})")
  let haystacks := ["", "a", "b", "é", "aa", "ab", "ba", "aab", "éab"]
  let mut count := 0
  for body in bodies do
    for inner in ["*", "*?", "+"] do
      for outer in ["", "*", "*?"] do
        for suffix in ["", "b", "$"] do
          let pattern := s!"(({body}){inner}){outer}{suffix}"
          let .ok e := Regex.Syntax.Parser.parse pattern
            | throw (IO.userError s!"failed to parse generated pattern {pattern}")
          let nfa := Regex.NFA.compile e
          for hay in haystacks do
            for p in starts hay do
              let spec := firstAt nfa.nodes nfa.start p
              let vm := anchoredVM e p
              let bt := Regex.Backtracker.captureAnchoredSlots nfa
                Regex.NFA.compile_wf p
              let project := fun (result : Option (hay.Pos × Slots hay)) =>
                result.map fun (q, slots) => (q.offset.byteIdx, (List.range (nfa.maxTag + 1)).map fun i =>
                  (slots i).map (fun x : hay.Pos => x.offset.byteIdx))
              unless project spec == project vm && project spec == project bt do
                throw (IO.userError s!"{pattern} on {repr hay} at {p.offset.byteIdx}: spec {repr (project spec)}; VM {repr (project vm)}; backtracker {repr (project bt)}")
              count := count + 1
  IO.println s!"{count} anchored observations agree (all slots of the production NFA)"

-- Equal (pc, position) need not have equal standalone suffixes when the
-- path-local visited sets differ. A global proof needs a frontier invariant.
example :
    let code : Array Regex.NFA.Node := #[.epsilon 1, .done]
    let slots : Regex.NFA.Semantics.Backtracking.Slots "" := fun _ => none
    (Regex.NFA.Semantics.Backtracking.explore code 2 0 "".endPos [] slots).first.isSome = true ∧
      (Regex.NFA.Semantics.Backtracking.explore code 2 0 "".endPos [1] slots).first.isSome = false := by
  decide

private def anchoredEndpoint (e : Regex.Data.Expr) {s : String} (p : s.Pos) : Option Nat :=
  (Regex.VM.captureAnchoredWithEnd (Regex.HistoryStrategy s) (Regex.NFA.compile e)
    Regex.NFA.compile_wf p).map fun result => result.1.offset.byteIdx

-- Retain the earlier empty match if the higher-priority path fails later.
#guard anchoredEndpoint (.alternate (.concat (.char 'é') (.char 'b')) .epsilon)
    "éx".startPos == some 0
-- Replace the earlier empty match if the higher-priority path succeeds.
#guard anchoredEndpoint (.loop false true (.char 'é')) "éx".startPos == some 2

#guard (firstAt #[.char 'b' 1, .done] 0 "ab".startPos).isNone
#guard (firstAtOrAfter #[.char 'b' 1, .done] 0 "ab".startPos).map
  (fun r => r.1.offset.byteIdx) == some 1

/-- info: 'Regex.VM.captureNextWithEnd_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.captureNextWithEnd_erase

/-- info: 'Regex.NFA.Semantics.Backtracking.firstAtOrAfter_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.NFA.Semantics.Backtracking.firstAtOrAfter_some_iff

/-- info: 'Regex.VM.captureNextWithEnd_eq_firstAtOrAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.captureNextWithEnd_eq_firstAtOrAfter

/-- info: 'Regex.VM.captureNext_eq_firstAtOrAfter_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.captureNext_eq_firstAtOrAfter_slots

/-- info: 'Regex.IsSearchRegex.capture_eq_firstAtOrAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.IsSearchRegex.capture_eq_firstAtOrAfter

/-- info: 'Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter

/-- info: 'Regex.Backtracker.captureNextWithEnd_eq_firstAtOrAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.Backtracker.captureNextWithEnd_eq_firstAtOrAfter

/-- info: 'Regex.IsSearchRegex.get_zero_of_firstAtOrAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.IsSearchRegex.get_zero_of_firstAtOrAfter

/-- info: 'Regex.VM.captureAnchoredWithEnd_eq_explore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.captureAnchoredWithEnd_eq_explore

/-- info: 'Regex.VM.ClosureBatch.preserves_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.ClosureBatch.preserves_resume

/-- info: 'Regex.VM.ClosureBatch.preserves_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.ClosureBatch.preserves_first

/-- info: 'Regex.VM.firstThread_drop_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Regex.VM.firstThread_drop_later