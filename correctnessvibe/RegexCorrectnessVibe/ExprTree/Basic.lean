module

public import Regex.Data.Expr.Basic
import Regex.Data.String
public import RegexCorrectnessVibe.Backtracking.Tree

/-!
# Ordered matching semantics for regular expressions

`tree e p` describes all attempts to match `e` starting at the input position `p`.
Like `Expr.Captures`, we build a match from matches of the immediate subexpressions.
Where a derivation of `Expr.Captures` describes one success, our tree records the
order in which to try alternatives, including failed branches and duplicate successes.

The main difficulty is repetition. To prevent a loop from matching the empty
string indefinitely, we impose one rule: **along a single branch of the search,
we may not perform the same syntactic action twice at the same input position.**

Consuming a character advances the input position. We can therefore forget
all actions performed at the old position, including the action that consumed
the character. Only actions performed afterwards can restrict the next iteration.

The key observation is that we need not record all those later actions. It
suffices to remember **which action in the expression last advanced the input
position**. Together with the syntax of the expression, this tells us which
actions we may perform again without keeping an execution stack or a set of
visited locations.

## Reading the tree

`Tree.fail` is a failed attempt, `Tree.done x` a success, and `Tree.fork l r` a
choice that prefers `l` to `r`. `Tree.leaves` lists successes in priority order.
`Tree.first` returns the first such success, or `none` if there is no success.

The shape of the search tree reflects the choices we make while matching.
Whereas alternation introduces a fork, concatenation uses `Tree.bind` to replace
each successful leaf of the left operand with the tree for the right operand,
starting where that particular match ended. This preserves the forks and failures
on the left, so we try every continuation of a preferred match before moving on
to the next one. A capture group preserves the body's choices too, recording
where the group opened and closed for each successful match.

Branch order determines which match wins. For instance, `a | ab` on `ab`
prefers `a`, whereas the usual POSIX leftmost-longest rule prefers
`ab` because it is longer and starts at the same position. Greediness
also acts locally: it gives another iteration priority over stopping.

## How do we prevent infinite repetition?

For every natural number n, `ε*` has a derivation with n empty iterations.
This poses no problem when asking whether a derivation exists. But a greedy
search that always tries one more iteration first would never reach an exit.
The choice of how to prevent this affects both captures and match priority.

ECMAScript, as formalized in [Linden](https://doi.org/10.1145/3776710), rejects
an *optional* iteration that consumes no input. Thus `*` may take zero iterations
but may not count an empty match as one iteration. The mandatory first iteration
of `+` may be empty.

We target the repetition behavior of C++ RE2, Rust's `regex`, and Go's `regexp`.
Our rule allows an empty iteration as long as it does not repeat an action
at the same input position. The restriction applies to each branch separately:
at a fork, both branches inherit the restrictions from their common prefix,
but actions taken while exploring one branch impose no new restrictions on
the other.

Consider the greedy pattern `()*`, where `()` captures the empty string.
ECMAScript takes zero iterations and leaves the group unset. Here we can open
and close the group once, capturing the empty string. Starting a second
iteration would open the same group again without any intervening consumption,
so that attempt fails. We can still stop after one iteration. The zero-iteration
match also remains in the tree, with lower priority. Even for `ε*`, where neither
match captures anything, the two successes occupy distinct leaves.

## What counts as the same action?

An action belongs to a particular occurrence of an expression in the syntax.
In `a · a`, matching the first `a` and matching the second are different actions.
In `a*`, every iteration uses the same action to match `a`.

* `∅` fails immediately. `ε` succeeds without advancing.
* An anchor tests a condition at the current input position.
* A character or character class tests the next character and consumes it on success.
* In `l | r`, **choosing an arm is itself an action**. Matching the chosen arm
  then performs the actions of that arm.
* `l · r` matches `l`, then `r`. Concatenation adds no action of its own.
* A capture group records where it opens, matches its body, then records where
  it closes. Opening and closing are separate actions.
* After each iteration of `e+` or `e*`, the loop chooses whether to repeat or
  stop. A star also lets us choose whether to start at all. The last section
  explains when the initial choice and the choice after an iteration count as
  the same action.

Only a successful character or character-class match advances the input position.
We call this a *consuming action*. A word boundary, for example, may inspect the
characters on either side of the current position without consuming either one.

Two consequences will matter in the next example:

* If we chose `ε` in `ε | b`, we cannot come back in a later iteration and
  choose `b` at the same input position. The two arms are different outcomes
  of the same choice. We must advance before making that choice again.
* **Every iteration after the first must consume input.** Suppose a loop
  chooses to repeat at position `p`. To accept the next iteration, the loop
  must decide again whether to repeat or stop. If the body matched without
  advancing, the loop would make that decision twice at `p`. Even stopping
  would require making the forbidden choice.

## Can we match each iteration from scratch?

Suppose the body of a loop has just matched. Can we find the possible next
iterations simply by matching the body from where the previous match ended?
Consider the greedy repetition `U*` on `ab`, where

```
R = ε | b
U = (a | ε) · R
```

Parentheses here and below group expressions without capturing. Follow the
preferred first iteration: choose `a` on the left, consume it, then choose `ε`
in `R`. We are now just before `b`. Compare two ways to start `U` here:

* **Start a new search at `b`.** The `a` fails, so we take `ε` on the left.
  In `R` we can match `ε` or, as a second possibility, consume `b`.
* **Try the next iteration at `b`.** We can still choose `ε` on the left:
  we chose between `a` and `ε` before consuming `a`. But we made the choice
  in `R` *after* consuming `a`, right where we are now. The repetition rule forbids
  making it again. This attempt fails before we try either arm of `R`.

So `U*` first matches just `a`. It can match `ab` by going back to the first
iteration and choosing `b` there, but stopping after the preferred iteration
comes first. Requiring progress alone would miss the problem: consuming `b`
in the second iteration would advance the input, yet `R` cannot even start.

The starting position alone does not tell us which matches are available.
What information about the previous iteration do we need?

## Can we recover this information from the match tree?

We want a compositional semantics: the meaning of a compound expression should
be determined solely by the meanings of its immediate subexpressions. Ideally,
the meaning of each expression would just tell us, for every starting position,
the tree of attempts to match it from scratch. Each success would report where
it stopped and which capture slots it wrote. For a fixed input `s`, this is
exactly what `tree` gives us:

```
s.Pos → Tree (Result s)
```

Could we inspect this tree, including the branch we took in the previous
iteration, to decide what we can try next? If so, two bodies that give the
same tree at every starting position must also give the same tree under `*`.

In other words, writing `U*` and `V*` for greedy stars, we would expect

```
tree U = tree V  ⇒  tree (U*) = tree (V*)
```

Let's test that prediction by distributing concatenation over alternation:

```
U = (a | ε) · R
V = (a · R₁) | (ε · R₂)       where R₁ and R₂ are separate copies of R = ε | b
```

Matching `U` from scratch gives exactly the same tree as matching `V`.
Recall how `Tree.bind` works: it attaches the tree for `R` to each success
of `a | ε`. This gives a fork with `a` followed by `R` on the left and `ε`
followed by `R` on the right, just as in `V`. This works at every starting
position, even when `a` fails. The tree does not tell us whether the two
uses of `R` came from one occurrence or two.

Now try `V*` on `ab`. The first iteration consumes `a` and chooses `ε` in
`R₁`. In the second iteration, `a` fails, so we try `ε · R₂`. We have not yet
made the choice in `R₂`, so both alternatives are available. Choosing `ε`
would make the entire second iteration empty. As we saw above, only the first
iteration may be empty. Choosing `b` instead consumes a character, so the
second iteration succeeds and `V*` first matches `ab`.

Thus `tree U = tree V`, yet `tree (U*) ≠ tree (V*)`: even the first matches
are different. To define repetition compositionally, we need a richer meaning
for the body that preserves the distinction between reusing `R` and trying
a separate copy.

## What do we need to remember between iterations?

### Which actions can still matter?

To decide whether the next action is allowed, we could keep a record of every
action performed at the current position on this branch. An action already in
the record is *blocked*: performing it again here would violate the repetition
rule. Whenever we consume a character we can discard the entire record,
including the consuming action itself, since it took place at the old position.

Suppose an iteration consumes at least one character. The only actions we still
need to consider are those performed **after the last consuming action**.
Can we decide what to allow without recording all of them?

### What can we infer from the last consuming action?

Yes. It suffices to remember **which action in the expression last advanced
the input position**. The syntax tells us what must have happened afterwards.
For example, suppose `a` consumed the last character. In `a · ε` we then
matched `ε` at the new position. In `a | ε` we never tried `ε` on this branch.

We identify the action by a path through the syntax. In `(a | ε) · R`, the
path to `a` goes left twice: first into the concatenation's left operand, then
into the left alternative.

Suppose the next iteration reaches `e` without advancing and the path leads
inside `e`. Which actions must we check, and what do we pass to each child?

* **Alternation `l | r`.** If `l` consumed the last character, we chose `l`
  before advancing, so we may choose again at the current input position.
  To match `l`, remove the first left step and use the rest of the path inside
  `l`. Try `r` from scratch because the previous iteration did not take it.
  The case where `r` consumed the last character is symmetric.
* **Concatenation `l · r`.** If `l` consumed the last character, use the rest
  of the path inside `l`. The previous iteration then matched `r` without
  advancing, so we can start `r` again only if `l` advances the input first.
  If `r` consumed the last character, we finished `l` earlier. Try `l` from
  scratch. If it matches without advancing, pass the remaining path to `r`;
  if it advances, try `r` from scratch too.
* **Capture group.** We opened the group before consuming the last character
  and closed it afterwards. We can open it again and pass the path unchanged
  to the body. The body must advance before we can close the group again.
* **Repetition.** If `e` is itself a loop, we must also account for the choice
  the inner loop made to stop during the previous iteration of the outer loop.
  See *Matching a nested loop again* below.

We need only enough information to make these decisions. In `a · (ε | ε)`,
for instance, we cannot tell which `ε` matched. Either way, the choice itself
is blocked until the input advances. After that, neither arm is restricted.

### Giving each expression a richer meaning

The body needs to report the path on success and accept it as input in the
next iteration. Instead of `s.Pos → Tree (Result s)`, we give each expression
a meaning with an extra argument and richer leaves. Expanding `Meaning` gives:

```
eval : Expr → s.Pos → Mark → Tree (Hit s)
```

Each successful match of `e` produces a `Hit`:

* `stop` is where the match ended.
* `writes` lists the capture slot updates in order, including repeated updates.
* `last` is `none` for an empty match or `some r` for the path to the last
  consuming action. A `ConsumePath` records `left` or `right` at each binary
  expression and `here` at the consuming leaf. Groups and loops need no step.

To match `e` at position `p`, call `eval e p none` for a fresh attempt or
`eval e p (some r)` when the path `r` marks an action inside `e`. If the first
action is blocked, the caller returns `.fail` without calling `eval`.

After the preferred first iteration of `U*` on `ab`, the next iteration starts
just before `b`. Until we advance, the calls look like this:

```
Expression             Mark passed to eval
U = (a | ε) · R        some (.left (.left .here))
a | ε                  some (.left .here)
a                      some .here
ε in (a | ε)           none
R = ε | b              no call: the choice in R is blocked
```

Read the first three rows upwards to see how the first iteration builds
`Hit.last`, and downwards to see how the next iteration uses it.
The `a` can be tested again but fails on `b`. Taking `ε` instead leaves us
where we already made the choice in `R`, so we cannot enter `R` again.

At the top level, `tree` starts with `none` and keeps only `stop` and `writes`
from each successful leaf.

## Starting a loop and continuing it

We describe `e*` as a choice between matching `e+` and stopping immediately.
To describe `e+`, we match `e` once and then decide how to finish the loop.
Call this remaining part the *tail*. Here is the structure of the choices,
leaving out the checks for repeated actions and capture updates for the moment:

```
plus(e) = match(e) >>= tail(e)
star(e) = choice(plus(e), stop with zero iterations)
tail(e) = choice(match(e) >>= tail(e), stop with the accumulated result)
```

Here `>>=` is `Tree.bind`: as in concatenation, substitute the continuation
at each successful leaf. `eval` starts a loop. `evalLoopTail` takes the result
of one or more accepted iterations and offers both ways to finish. Greedy
loops try another iteration first; lazy loops try stopping first.

### Which actions belong to a loop?

* **`e+`** has one choice: repeat or stop after an iteration. There is no
  choice before the first attempt to match `e`.
* **`e*` with `e.mustConsume = false`** has separate choices for starting and
  continuing. In `()*`, for example, we choose to start and the group captures
  the empty string. If stopping required making the initial choice again, we
  would have to make it twice at the same position. The repetition rule would
  forbid us to stop with the one-iteration capture we want.
* **`e*` with `e.mustConsume = true`** uses one choice both to start and to
  continue. This works because every successful match of `e` advances the
  input before the loop next needs to choose. The test is conservative:
  `false` does not guarantee that an empty match exists.

### Continuing a loop

`evalLoopTail` always lets us stop with the iterations accepted so far. To
continue, we need to answer two different questions.

**Can we start the body again?** If the previous iteration consumed nothing,
we already started the body at the current input position. The rule forbids
repeating its first action there. For example, if the first iteration of `U*`
takes both `ε` arms, we may choose to repeat, but the choice in `a | ε` is
already blocked. If the previous iteration consumed input, we can start the
body again with the path to its last consuming action.

**Can we accept a successful body match?** Let `x` be the match so far and `y`
the body match. We chose to repeat at `x.stop`, so we cannot choose again
there, even to stop. This is why `evalLoopTail` requires `x.stop < y.stop`.

### Matching a nested loop again

In `(a*)+` on `aa`, the inner star can consume both characters in one go.
Consider instead the branch where it consumes the first `a` and stops. The
outer plus now tries to start the inner star again just before the second `a`.

In our semantics, starting the star requires the same choice the star just
used to stop. No character has been consumed since then, so the attempt fails.
If we used separate choices instead, the star could start again and consume
the second `a`. The tree would have another way to match `aa`, even though
the preferred match would be the same.

For a star with `mustConsume = false`, the initial choice is separate, so
the star can take zero iterations or try its body. An inner plus must try
its body. In either case, the body must advance before the inner loop can
make the choice it used to stop in the previous outer iteration.

For background on these choices, see
[Rust regex issue 779](https://github.com/rust-lang/regex/issues/779)
and [Go's treatment of star](https://go.dev/src/regexp/syntax/compile.go#L252).
We intend this semantics to agree with the repetition behavior of RE2, Rust's
`regex`, and Go's `regexp`. We have not proved that agreement.
-/

open Regex.NFA.Semantics.Backtracking (Tree)

@[expose] public section

namespace Regex.Data.Expr.Ordered

/-- Capture updates `(slot, position)` in execution order. Opening group `i` writes
slot `2*i`; closing it writes `2*i+1`. List append preserves repeated updates. -/
abbrev Writes (s : String) := List (Nat × s.Pos)

/-- One successful match as reported by `tree`: the position where it ended and
the ordered capture updates to apply. -/
abbrev Result (s : String) := s.Pos × Writes s

/-- A path to an action that consumes input. `left` and `right` select a child of
an alternation or concatenation. Groups and loops add no step. `here` names a
character or character class. See “What can we infer from the last consuming action?”
in the module documentation for how the syntax determines which actions are blocked. -/
inductive ConsumePath where
  | here | left (r : ConsumePath) | right (r : ConsumePath)

/-- The local information passed to `eval`. `none` starts a fresh match. `some r`
means an earlier match of this occurrence ended at the current position and
`r` identifies its last consuming action. A blocked entry needs no mark:
the caller returns `.fail` without invoking `eval`. -/
abbrev Mark := Option ConsumePath

/-- `lhs m` removes a leading `left` step. If the path points elsewhere, the left
operand can start fresh, so we pass `none`. -/
def lhs : Mark → Mark | some (.left r) => some r | _ => none

/-- `rhs m` removes a leading `right` step and returns `none` otherwise. In a
concatenation, `eval` must first rule out a blocked right entry: a path on the
left can mean the right operand already matched at the current position. -/
def rhs : Mark → Mark | some (.right r) => some r | _ => none

/-- A success inside `eval`. `stop` and `writes` give the match result. `last` is
`none` if this match consumed nothing, or `some r` for its last consuming action
relative to the expression. `evalLoopTail` uses this path to start another iteration. -/
structure Hit (s : String) where
  stop : s.Pos
  writes : Writes s := []
  last : Mark := none

variable {s : String}

/-- `f p m` builds the ordered tree of attempts from position `p` with mark `m`.
As described in “Giving each expression a richer meaning”, `Mark` carries a path
into a match and each successful `Hit` can report a new path. -/
abbrev Meaning (s : String) := s.Pos → Mark → Tree (Hit s)

/-- `choice g a b` orders the iteration `a` and the exit `b`. A greedy loop tries
`a` first; a lazy loop tries `b` first. Both remain in the tree. -/
def choice (g : Bool) (a b : Tree (Hit s)) := if g then Tree.fork a b else Tree.fork b a

/-- `evalLoopTail g body x` offers another iteration or stops with `x`, in the
order specified by `g`. See “Continuing a loop” in the module documentation.

On entry, at least one iteration has been accepted and the repeat-or-stop choice
is still available at `x.stop`. `x.writes` covers all accepted iterations;
`x.last` describes the most recent one.

The two checks enforce the same rule at different actions. If `x.last = none`,
the body's first action is blocked. Otherwise `body` may succeed, but only
`x.stop < y.stop` lets us make the repeat-or-stop choice again. This inequality
also proves termination. Neither check removes the option of stopping with `x`. -/
def evalLoopTail (g : Bool) (body : Meaning s) (x : Hit s) : Tree (Hit s) :=
  let again := match x.last with
    -- The first iteration started and ended here. Starting the body again
    -- would repeat its first action, so we fail without calling `body`.
    | none => Tree.fail
    -- The last iteration advanced the input. Start the body again, using `r`
    -- to check actions performed after its last consuming action.
    | some r => (body x.stop (some r)).bind fun y =>
      -- We chose to repeat at `x.stop`. If `y` ends there too, accepting it
      -- would make us choose again at the same position. Reject just that leaf.
      -- Advancing also leaves less input for the recursive call.
      if _h : x.stop < y.stop then
        -- Pass `y.last` to the next iteration, but keep the capture
        -- updates of every accepted iteration.
        evalLoopTail g body { y with writes := x.writes ++ y.writes }
      else .fail
  -- Even if every attempt to repeat fails, we can still stop with `x`.
  choice g again (.done x)
termination_by x.stop
decreasing_by exact _h

/-- `atom ok p m` consumes one character if it exists and passes `ok`.
We can ignore `m`: even with `some .here`, the earlier consuming action took
place before advancing to `p`. A new success reports `some .here`. -/
def atom (ok : Char → Bool) : Meaning s := fun p _ =>
  if h : p ≠ s.endPos then
    if ok (p.get h) then .done ⟨p.next h, [], some .here⟩ else .fail
  else .fail

/-- `eval e p m` matches `e` from its entry at `p` and returns a `Tree (Hit s)`.
The cases implement the rules in “What can we infer from the last consuming
action?” and “Starting a loop and continuing it” in the module documentation.

On calls reachable from `tree`, the caller has ruled out a blocked entry and
any path in `m` belongs to `e`. The type alone does not enforce these conditions.

For each successful leaf `x`, the caller can use the following facts:

* If `x.stop = p`, then `x.last = none`. The entry of `e` is now blocked and
  restrictions outside `e` still apply.
* Otherwise `p < x.stop` and `x.last = some r`. The caller can use `r` to match
  `e` again at `x.stop`. Earlier restrictions outside `e` no longer apply. -/
def eval : Expr → Meaning s
  | .empty => fun _ _ => .fail
  -- Neither ε nor an anchor consumes input, so neither can inherit a path.
  -- An anchor may inspect the input, but once the caller lets us try it,
  -- only the test can fail. Both forms leave the position unchanged.
  | .epsilon => fun p _ => .done ⟨p, [], none⟩
  | .anchor a => fun p _ => if a.test p then .done ⟨p, [], none⟩ else .fail
  | .char c => atom (· == c)
  | .classes cs => atom (fun c => decide (c ∈ cs))
  -- We chose an arm before consuming the last character, so we may choose
  -- again at `p`. Only the arm we took inherits a path. In `V` above,
  -- consuming `a` in the left arm leaves the right copy of `R` fresh.
  | .alternate a b => fun p m => .fork
      -- Prefix the path to the consuming action with the chosen arm.
      -- An empty match has no path to extend.
      ((eval a p (lhs m)).bind fun x => .done { x with last := x.last.map .left })
      ((eval b p (rhs m)).bind fun x => .done { x with last := x.last.map .right })
  -- If `b` consumed the last character, we finished `a` at an earlier
  -- position, so `lhs m` lets us try `a` from scratch.
  | .concat a b => fun p m =>
      (eval a p (lhs m)).bind fun x =>
        -- Can we start `b`? If `a` consumed the previous match's last character, we must
        -- have matched `b` without advancing. If `a` leaves us at `p`
        -- this time, starting `b` would repeat its first action.
        -- After `(a | ε) · $` matches the final `a`, the next iteration
        -- fails here on the `ε` branch even though `$` would still hold.
        if x.stop = p ∧ (lhs m).isSome then .fail else
        -- If `a` consumed nothing, any earlier restrictions inside `b` still
        -- apply. Recover them from `m`: `x.last` only describes `a` this
        -- time. If `a` advanced, we can start `b` from scratch.
        (eval b x.stop (if x.stop = p then rhs m else none)).bind fun y =>
          -- If `b` consumed input, it consumed the last character. Otherwise
          -- keep the path from `a`, as in `a · ε`. Preserve both lists of
          -- capture updates in order, even if one match was empty.
          .done ⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩
  -- We opened the group before consuming the last character, so we may open it
  -- again at `p`. The path already describes the body: there is only one child.
  | .group tag a => fun p m =>
      (eval a p m).bind fun x =>
        -- Can we close the group? With a mark, we already closed it at
        -- `p` after consuming the last character. In `group 1 (a | ε)`,
        -- the `ε` arm can match in the next iteration, but closing at `p`
        -- would repeat the close. Consuming input would let us close again.
        if x.stop = p ∧ m.isSome then .fail else
        -- Record the opening before the body's capture updates and the close
        -- after them. Writing a slot more than once is allowed.
        .done { x with writes := (2*tag,p) :: x.writes ++ [(2*tag+1,x.stop)] }
  | .loop req g a => fun p m =>
      -- Can we start this loop again? A star whose body passes `mustConsume`
      -- uses the same choice to start and to repeat. With a mark, we already
      -- made that choice to stop at `p`. Even choosing zero iterations now
      -- would repeat the choice, so neither branch is available.
      if !req && a.mustConsume && m.isSome then .fail else
      -- On re-entry, the last consuming action of the loop belongs to its
      -- body. Pass the same path when trying the first iteration of this call.
      let take := (eval a p m).bind fun x =>
        -- Can we now choose whether to repeat? If `m` is present, we used
        -- that choice to stop at `p` last time. An empty body brings us
        -- straight back to it. On a fresh call, an empty first match can
        -- reach this choice for the first time, as in `ε*`.
        if x.stop = p ∧ m.isSome then .fail else
        evalLoopTail g (eval a) x
      -- A plus must take the body. A star can also stop without entering
      -- it. When the initial choice is separate, this exit is available
      -- even if `take` fails at the repeat-or-stop choice above.
      if req then take else choice g take (.done ⟨p, [], none⟩)

/-- `tree e p` starts `eval` at exactly `p` with no inherited restrictions.
`Tree.bind` drops `Hit.last` at each success while preserving the order of
choices, failed branches, and duplicate results. -/
def tree (e : Expr) (p : s.Pos) : Tree (Result s) :=
  (eval e p none).bind fun x => .done (x.stop, x.writes)


end Regex.Data.Expr.Ordered