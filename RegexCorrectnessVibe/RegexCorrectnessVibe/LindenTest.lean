import Regex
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

#print axioms captures_of_leaf
#print axioms projects_iff_captures
#print axioms endpoints_iff_captures
#print axioms keep_iff_old_mem
