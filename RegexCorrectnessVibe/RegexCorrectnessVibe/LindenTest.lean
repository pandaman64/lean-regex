import Regex
import Regex.Syntax.Parser
import RegexCorrectnessVibe.AnchoredVM
import RegexCorrectnessVibe.PikeBridge
import RegexCorrectnessVibe.LindenCorrespondence

open Regex.Data
open Regex.Data.Expr.Linden

-- Left choice, not longest match.
example : observe (.alternate (.char 'a') (.concat (.char 'a') (.char 'b')))
    "ab".startPos [] true = some (1, []) := by decide

-- Continuation failure must retry a lower-priority success of the prefix.
example : observe (.concat (.alternate (.char 'a') (.concat (.char 'a') (.char 'b'))) (.char 'c'))
    "abc".startPos [] true = some (3, []) := by decide

example : observe (.star true (.char 'a')) "aa".startPos [] true = some (2, []) := by decide
example : observe (.star false (.char 'a')) "aa".startPos [] true = some (0, []) := by decide

-- Rejecting the empty iteration must not prune the other alternative.
example : observe (.star true (.alternate .epsilon (.char 'é'))) "é".startPos [] true =
    some (2, []) := by decide

-- Same trace, different policy for a group skipped in the last iteration.
private def repeated : Expr := .star true (.group 1 (.alternate (.group 2 (.char 'a')) (.char 'b')))

example : observe repeated "ab".startPos [1, 2] true =
    some (2, [some (1, 2), none]) := by decide
example : observe repeated "ab".startPos [1, 2] false =
    some (2, [some (1, 2), some (0, 1)]) := by decide

-- Concrete counterexample to unconditional equality of capture histories.
example :
    let p := "".startPos
    (Expr.star true (.group 1 .epsilon)).Captures p p
      (.concat (.group 1 p p .empty) .empty) :=
  .starConcat (.group .epsilon) .starEpsilon

example : ¬ Projects (tree (.star true (.group 1 .epsilon)) "".startPos) "".startPos
    (.concat (.group 1 "".startPos "".startPos .empty) .empty) := by
  simp [Projects, tree, remaining, repeatTree, Tree.leaves, Trace.history]

-- Compare the port with the actual lean-regex capture API, not only its relation.
private def captured (re : Regex) (s : String) (i : Nat) : Option String :=
  (re.capture s >>= (·.get i)).map (·.copy)

#guard_msgs in
#eval show IO Unit from do
  unless captured (re! "((a)|b)*") "ab" 2 == some "a" do
    throw (IO.userError "expected the earlier iteration’s capture")
  unless captured (re! "()*") "" 1 == some "" do
    throw (IO.userError "expected a participating empty capture")
example : observe (.star true (.group 1 .epsilon)) "".startPos [1] false =
    some (0, [none]) := by decide

-- With nonzero fuel the iteration is tried, but its empty capture is discarded.
example : observe (.star true (.group 1 .epsilon)) "x".startPos [1] false =
    some (0, [none]) := by decide

-- The Lean policy differs from the Linden policy even at end of input.
example : observeLocal (.star true (.group 1 .epsilon)) "".startPos [1] =
    some (0, [some (0, 0)]) := by decide

#eval show IO Unit from do
  let e : Expr := .char 'a'
  unless observeAnchored e "ba".startPos [] == none do
    throw (IO.userError "anchored VM must not restart at the later a")

private def expectAnchored (pattern hay : String) (expected : Observation) : IO Unit := do
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError s!"failed to parse regression pattern {pattern}")
  let tags := List.range (captureBound e)
  let spec := observeLean e hay.startPos tags
  let vm := observeAnchored e hay.startPos tags
  unless spec == expected && vm == expected do
    throw (IO.userError s!"{pattern} on {repr hay}: expected {repr expected}; spec {repr spec}; VM {repr vm}")

#eval show IO Unit from do
  expectAnchored "()*" "" (some (0, [some (0, 0), some (0, 0)]))
  expectAnchored "()*?" "" (some (0, [some (0, 0), none]))
  expectAnchored "^(|a)*b$" "ab" (some (2, [some (0, 2), some (0, 1)]))
  expectAnchored "^(a|$)*$" "a" (some (1, [some (0, 1), some (0, 1)]))
  expectAnchored "^(a|$)+$" "a" (some (1, [some (0, 1), some (1, 1)]))
  expectAnchored "((a)|b)*" "ab" (some (2, [some (0, 2), some (1, 2), some (0, 1)]))
  expectAnchored "((|é)*)*b" "éb" (some (3, [some (0, 3), some (0, 2), some (0, 2)]))

-- The local progress rule cannot explain the VM's writes after this nested
-- repetition. The same endpoint is not evidence of capture equivalence.
#eval show IO Unit from do
  let pattern := "(((b|(a*?)))+)*"
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError "failed to parse nested-repeat witness")
  let hay := "ba"
  let tags := List.range (captureBound e)
  let localResult := some (2, [some (0, 2), some (1, 2), some (1, 2), some (1, 2), some (1, 2)])
  let vmResult := some (2, [some (0, 2), some (1, 2), some (2, 2), some (2, 2), some (2, 2)])
  unless observeLocal e hay.startPos tags == localResult do
    throw (IO.userError "local-rule witness changed")
  expectAnchored pattern hay vmResult

-- A fixed position is not necessarily the beginning of the string.
#eval show IO Unit from do
  let s := "éa"
  let p := s.startPos.next (by decide)
  let e : Expr := .group 0 (.char 'a')
  let expected : Observation := some (3, [some (2, 3)])
  unless observeLean e p [0] == expected && observeAnchored e p [0] == expected do
    throw (IO.userError "nonzero UTF-8 start offset")
  unless observeAnchored e p [captureBound e] == some (3, [none]) do
    throw (IO.userError "the synthetic endpoint tag must not appear in observations")

private def expectUnanchored (pattern hay : String) (expected : Observation)
    (atEnd : Bool := false) : IO Unit := do
  let .ok e := Regex.Syntax.Parser.parse pattern
    | throw (IO.userError s!"failed to parse unanchored regression pattern {pattern}")
  let p := if atEnd then hay.endPos else hay.startPos
  let nfa := Regex.NFA.compile e
  let wf := Regex.NFA.compile_wf (e := e)
  let vm : Option (String.Pos hay × List (Nat × String.Pos hay)) :=
    Regex.VM.captureNextWithEnd (Regex.HistoryStrategy hay) nfa wf p
  let tags := List.range (captureBound e)
  let observeSlots := fun (r : Option (String.Pos hay × Expr.Ordered.Slots hay)) =>
    Expr.Fixed.observeResult r tags
  let actual := observeSlots (vm.map (fun (q, h) => (q, Expr.Ordered.historySlots h)))
  let spec := Expr.Ordered.firstAtOrAfter (Expr.Ordered.fromNFA nfa).code nfa.start p
  let specified := observeSlots (spec.map Prod.snd)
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
  let spec := Expr.Ordered.firstAtOrAfter (Expr.Ordered.fromNFA re.nfa).code re.nfa.start hay.startPos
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
  let result := Expr.Ordered.firstAtOrAfter (Expr.Ordered.fromNFA re.nfa).code re.nfa.start p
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
  let mut fixedCount := 0
  for body in bodies do
    for inner in ["*", "*?", "+"] do
      for outer in ["", "*", "*?"] do
        for suffix in ["", "b", "$"] do
          let pattern := s!"(({body}){inner}){outer}{suffix}"
          let .ok e := Regex.Syntax.Parser.parse pattern
            | throw (IO.userError s!"failed to parse generated pattern {pattern}")
          let .ok fixed := Regex.Data.Expr.Fixed.parse pattern
            | throw (IO.userError s!"failed to lower generated pattern {pattern}")
          let tags := List.range (captureBound e)
          for hay in haystacks do
            for p in starts hay do
              let spec := observeLean e p tags
              let vm := observeAnchored e p tags
              unless spec == vm do
                throw (IO.userError s!"{pattern} on {repr hay} at {p.offset.byteIdx}: spec {repr spec}; VM {repr vm}")
              count := count + 1
              let fixedSpec := Regex.Data.Expr.Fixed.observe fixed p tags
              let fixedVM := Regex.Data.Expr.Fixed.observeVM fixed p tags
              unless fixedSpec == fixedVM do
                throw (IO.userError s!"fixed {pattern} on {repr hay} at {p.offset.byteIdx}: spec {repr fixedSpec}; VM {repr fixedVM}")
              let direct := Regex.Data.Expr.Fixed.observeVMWithEnd fixed p tags
              unless fixedSpec == direct do
                throw (IO.userError s!"direct endpoint {pattern} on {repr hay} at {p.offset.byteIdx}: spec {repr fixedSpec}; VM {repr direct}")
              fixedCount := fixedCount + 1
  IO.println s!"{count} legacy and {fixedCount} fixed anchored observations agree (including direct endpoint VM)"

private def expectFixed (pattern hay : String) (expected : Observation) : IO Unit := do
  let e ← IO.ofExcept (Regex.Data.Expr.Fixed.parse pattern |>.mapError toString)
  let tags := List.range (Regex.Data.Expr.Fixed.bound e)
  let spec := Regex.Data.Expr.Fixed.observe e hay.startPos tags
  let vm := Regex.Data.Expr.Fixed.observeVM e hay.startPos tags
  unless spec == expected && vm == expected do
    throw (IO.userError s!"fixed {pattern} on {repr hay}: expected {repr expected}; spec {repr spec}; VM {repr vm}")

#eval show IO Unit from do
  expectFixed "(((b|(a*?)))+)*" "ba"
    (some (2, [some (0, 2), some (0, 2), some (1, 2), some (1, 2), some (1, 2)]))
  expectFixed "^(a|$)+$" "a" (some (1, [some (0, 1), some (0, 1)]))
  expectFixed "^(a|$)(a|$)*$" "a" (some (1, [some (0, 1), some (0, 1), some (1, 1)]))
  expectFixed "^(a|$){1,}$" "a" (some (1, [some (0, 1), some (0, 1)]))
  expectFixed "^(a|$){2,}$" "a" (some (1, [some (0, 1), some (1, 1)]))
  expectFixed "()+" "" (some (0, [some (0, 0), some (0, 0)]))
  expectFixed "a+?" "aa" (some (1, [some (0, 1)]))
  expectFixed "^(|a)+?b$" "ab" (some (2, [some (0, 2), some (0, 1)]))
  expectFixed "^(|a){2,}?b$" "ab" (some (2, [some (0, 2), some (0, 1)]))
  expectFixed "^(|a){2,}?b$" "b" (some (1, [some (0, 1), some (0, 0)]))

-- The compiler theorem starts after parsing. Check the unchanged lowering
-- and capture numbering on finite repeats and inline flag scopes separately.
#eval show IO Unit from do
  for (pattern, hay) in [("(a){0,2}?", "aaa"), ("(a){1,2}?", "aaa"),
      ("^(?i:(a){2})(b)?$", "Aa"), ("^(?i:(a){2})(b)?$", "AaB"),
      ("^((a)?){2}$", "a")] do
    let .ok legacy := Regex.Syntax.Parser.parse pattern
      | throw (IO.userError s!"failed to parse parity pattern {pattern}")
    let fixed ← IO.ofExcept (Regex.Data.Expr.Fixed.parse pattern |>.mapError toString)
    let tags := List.range (captureBound legacy)
    let expected := observeAnchored legacy hay.startPos tags
    unless Regex.Data.Expr.Fixed.bound fixed == captureBound legacy &&
        Regex.Data.Expr.Fixed.observeVM fixed hay.startPos tags == expected do
      throw (IO.userError s!"parser parity: {pattern} on {repr hay}")

-- Test whole trees inside continuations and enclosing repeats as well as at
-- the root. The root equality theorem alone does not cover the contexts.
private def compareTree {s : String} (slots : Nat) :
    Tree (s.Pos × Regex.Data.Expr.Ordered.Slots s) →
      Tree (s.Pos × Regex.Data.Expr.Ordered.Slots s) → Bool
  | .fail, .fail => true
  | .done (p, a), .done (q, b) => p == q && (List.range slots).all (fun i => a i == b i)
  | .fork l₁ r₁, .fork l₂ r₂ => compareTree slots l₁ l₂ && compareTree slots r₁ r₂
  | _, _ => false

#eval show IO Unit from do
  let mut count := 0
  for body in ["", "a", "é", "$", "()", "(|a)", "(a|())", "((|a)*)", "((b|(a*?))+)"] do
    let .ok e := Regex.Data.Expr.Fixed.parse body
      | throw (IO.userError s!"cannot parse {body}")
    for greedy in [true, false] do
      let l : Regex.Data.Expr.Fixed.Term := .loop false greedy e
      let r := Regex.Data.Expr.Fixed.optional greedy (.loop true greedy e)
      for hay in ["", "a", "é", "ab", "ba", "éa"] do
        for p in starts hay do
          for (name, wrap) in [("root", id), ("suffix", fun e => .concat e (.atom (.char 'b'))),
              ("repeat", fun e => .loop false true e)] do
            let lt := Regex.Data.Expr.Fixed.searchTree (wrap l) p
            let rt := Regex.Data.Expr.Fixed.searchTree (wrap r) p
            unless compareTree (2 * Regex.Data.Expr.Fixed.bound e) lt rt do
              throw (IO.userError s!"tree mismatch ({name}): {body}, greedy={greedy}, {repr hay} at {p.offset.byteIdx}")
            count := count + 1
  IO.println s!"{count} whole-tree comparisons agree"

-- Equal (pc, position) need not have equal standalone suffixes when the
-- path-local visited sets differ. A global proof needs a frontier invariant.
example :
    let code : Array Regex.Data.Expr.Ordered.Control := #[.jump 1, .accept]
    let slots : Regex.Data.Expr.Ordered.Slots "" := fun _ => none
    (Regex.Data.Expr.Ordered.explore code 2 0 "".endPos [] slots).first.isSome = true ∧
      (Regex.Data.Expr.Ordered.explore code 2 0 "".endPos [1] slots).first.isSome = false := by
  decide

#eval show IO Unit from do
  let s := "é"
  let e : Regex.Data.Expr.Fixed.Term := .concat (.atom (.anchor .eos))
    (.group 0 (.group 1 (.atom .epsilon)))
  let expected : Observation := some (2, [some (2, 2), some (2, 2)])
  unless Regex.Data.Expr.Fixed.observe e s.endPos [0, 1] == expected &&
      Regex.Data.Expr.Fixed.observeVM e s.endPos [0, 1] == expected do
    throw (IO.userError "end-of-input epsilon closure did not preserve capture slots")

private def anchoredEndpoint (e : Regex.Data.Expr) {s : String} (p : s.Pos) : Option Nat :=
  (Regex.VM.captureAnchoredWithEnd (Regex.HistoryStrategy s) (Regex.NFA.compile e)
    Regex.NFA.compile_wf p).map fun result => result.1.offset.byteIdx

-- Retain the earlier empty match if the higher-priority path fails later.
#guard anchoredEndpoint (.alternate (.concat (.char 'é') (.char 'b')) .epsilon)
    "éx".startPos == some 0
-- Replace the earlier empty match if the higher-priority path succeeds.
#guard anchoredEndpoint (.star true (.char 'é')) "éx".startPos == some 2

#print axioms Regex.VM.captureNextWithEnd_erase
#print axioms Regex.Data.Expr.Ordered.firstAtOrAfter_some_iff
#print axioms Regex.Data.Expr.Ordered.captureNextWithEnd_eq_firstAtOrAfter
#print axioms Regex.Data.Expr.Ordered.captureNext_eq_firstAtOrAfter_slots
#print axioms Regex.IsSearchRegex.capture_eq_firstAtOrAfter
#print axioms Regex.IsSearchRegex.get_zero_of_firstAtOrAfter
#print axioms Regex.Data.Expr.Ordered.captureAnchoredWithEnd_eq_explore
#print axioms Regex.Data.Expr.Ordered.fixed_captureAnchoredWithEnd_eq_first
#print axioms Regex.Data.Expr.Fixed.observeVMWithEnd_eq_observe
#print axioms Regex.Data.Expr.Ordered.ClosureBatch.preserves_resume
#print axioms Regex.Data.Expr.Ordered.ClosureBatch.preserves_first
#print axioms Regex.Data.Expr.Ordered.firstThread_drop_later
#print axioms Regex.Data.Expr.Fixed.star_tree_eq_optional_plus
#print axioms captures_of_leaf
#print axioms projects_iff_captures
#print axioms endpoints_iff_captures
#print axioms keep_iff_old_mem
#print axioms Regex.Data.Expr.Ordered.graph_eq_compile
#print axioms Regex.Data.Expr.Fixed.graph_eq_compile
#print axioms Regex.Data.Expr.Fixed.compile_wf
