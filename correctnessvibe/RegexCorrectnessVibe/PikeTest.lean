import Regex
import Regex.Syntax.Parser
import RegexCorrectnessVibe.PikeBridge

open Regex.Data
open Regex.Data.Expr.Ordered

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
  let spec := observeSlots (anchoredFirst nfa.nodes nfa.start hay.startPos) tags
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
  let spec := Expr.Ordered.firstAtOrAfter nfa.nodes nfa.start p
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
  let re := { re with useBacktracker := false }
  let spec := Expr.Ordered.firstAtOrAfter re.nfa.nodes re.nfa.start hay.startPos
  let groups := re.capture hay
  let projected : Option (Regex.CapturedGroups hay) := spec.map fun (_, _, slots) =>
    ⟨(Expr.Ordered.slotsBuffer (re.maxTag + 1) slots).toArray⟩
  let spans := groups.map fun g => g.toArray.toList.map fun opt =>
    opt.map fun slice => (slice.startInclusive.offset.byteIdx, slice.endExclusive.offset.byteIdx)
  let offsets := fun (r : Option (Regex.CapturedGroups hay)) =>
    r.map fun g => g.buffer.map (fun p => p.offset.byteIdx)
  unless offsets groups == offsets projected && spans == expected do
    throw (IO.userError s!"public capture {pattern} on {repr hay}: expected {repr expected}; got {repr spans}")

#eval show IO Unit from do
  expectPublicCapture "(b)" "猫éb" (some [some (5, 6), some (5, 6)])
  expectPublicCapture "(ab*c)|(b)" "abbc" (some [some (0, 4), some (0, 4), none])
  expectPublicCapture "(ab*c)|(b)" "abbx" (some [some (1, 2), none, some (1, 2)])
  expectPublicCapture "($)|(b)" "猫" (some [some (3, 3), some (3, 3), none])
  expectPublicCapture "(b)" "猫" none

-- The scan begins inside the haystack, but a word boundary still sees its left context.
#eval show IO Unit from do
  let hay := "éxa a"
  let some p := hay.pos? ⟨3⟩ | throw (IO.userError "invalid test start")
  let re := re! "\\b(a)"
  let result := Expr.Ordered.firstAtOrAfter re.nfa.nodes re.nfa.start p
  let vm := Regex.VM.captureNextBuf re.nfa re.wf (re.maxTag + 1) p
  let projected := result.map fun (_, _, slots) => Expr.Ordered.slotsBuffer (re.maxTag + 1) slots
  unless decide (vm = projected) && result.map (fun (a, _, _) => a.offset.byteIdx) == some 5 do
    throw (IO.userError "unanchored search lost the original left context")

private def starts (s : String) : List s.Pos := go s.startPos where
  go (p : s.Pos) : List s.Pos :=
    p :: if h : p = s.endPos then [] else go (p.next h)
  termination_by p

-- Bounded differential coverage across alternation orders, two levels of
-- greedy/lazy quantification, continuation failure, and every UTF-8 boundary.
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
              let spec := anchoredFirst nfa.nodes nfa.start p
              let vm := anchoredVM e p
              let project := fun (result : Option (hay.Pos × Slots hay)) =>
                result.map fun (q, slots) => (q.offset.byteIdx, (List.range (nfa.maxTag + 1)).map fun i =>
                  (slots i).map (fun x : hay.Pos => x.offset.byteIdx))
              unless project spec == project vm do
                throw (IO.userError s!"{pattern} on {repr hay} at {p.offset.byteIdx}: spec {repr (project spec)}; VM {repr (project vm)}")
              count := count + 1
  IO.println s!"{count} anchored observations agree (all slots of the production NFA)"

-- Equal (pc, position) need not have equal standalone suffixes when the
-- path-local visited sets differ. A global proof needs a frontier invariant.
example :
    let code : Array Regex.NFA.Node := #[.epsilon 1, .done]
    let slots : Regex.Data.Expr.Ordered.Slots "" := fun _ => none
    (Regex.Data.Expr.Ordered.explore code 2 0 "".endPos [] slots).first.isSome = true ∧
      (Regex.Data.Expr.Ordered.explore code 2 0 "".endPos [1] slots).first.isSome = false := by
  decide

private def anchoredEndpoint (e : Regex.Data.Expr) {s : String} (p : s.Pos) : Option Nat :=
  (Regex.VM.captureAnchoredWithEnd (Regex.HistoryStrategy s) (Regex.NFA.compile e)
    Regex.NFA.compile_wf p).map fun result => result.1.offset.byteIdx

-- Retain the earlier empty match if the higher-priority path fails later.
#guard anchoredEndpoint (.alternate (.concat (.char 'é') (.char 'b')) .epsilon)
    "éx".startPos == some 0
-- Replace the earlier empty match if the higher-priority path succeeds.
#guard anchoredEndpoint (.loop false true (.char 'é')) "éx".startPos == some 2

#print axioms Regex.VM.captureNextWithEnd_erase
#print axioms Regex.Data.Expr.Ordered.firstAtOrAfter_some_iff
#print axioms Regex.Data.Expr.Ordered.captureNextWithEnd_eq_firstAtOrAfter
#print axioms Regex.Data.Expr.Ordered.captureNext_eq_firstAtOrAfter_slots
#print axioms Regex.IsSearchRegex.capture_eq_firstAtOrAfter
#print axioms Regex.IsSearchRegex.get_zero_of_firstAtOrAfter
#print axioms Regex.Data.Expr.Ordered.captureAnchoredWithEnd_eq_explore
#print axioms Regex.Data.Expr.Ordered.ClosureBatch.preserves_resume
#print axioms Regex.Data.Expr.Ordered.ClosureBatch.preserves_first
#print axioms Regex.Data.Expr.Ordered.firstThread_drop_later
