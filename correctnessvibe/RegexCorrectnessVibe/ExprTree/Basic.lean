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

## Why restrict retries?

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

Compare two expressions that just matched `a`. In both, the left child consumed
the last character. The syntax tells us what had to happen next:

* In `a · ε` we then matched `ε` at the new position. The right operand is blocked.
* In `a | ε` we chose the left arm before consuming `a` and never tried `ε` on
  this branch. At the new position we may choose again and either arm is available.

For a larger expression, follow the path to the last consuming action. At each
step the enclosing expression tells us what happened outside the child we follow:

* **Alternation.** We made the choice before consuming the character. The other
  arm was not taken, so we can try it from scratch.
* **Concatenation.** If the right operand consumed the last character, we
  finished the left operand earlier, so we can try it from scratch. If the left
  operand consumed the last character, the right operand must have matched
  without advancing. Its first action is blocked at the current position.
* **Group.** We opened the group before consuming the character and closed it
  afterwards. We may open it again, but we cannot close it again unless the
  body advances the input.
* **Loop.** To finish the loop we chose to stop after the body consumed its
  last character. We cannot make that choice again here. The last section
  explains when this also prevents us from starting the loop again.

Apply the same reasoning inside the child until we reach the character or
character class that consumed the input. We need not reconstruct the entire
match. In `a · (ε | ε)`, for instance, we cannot tell which `ε` matched.
Either way the choice itself is blocked. Until we advance we cannot reach
either arm, and once we advance it no longer matters which one we used.

### How do we use this information on a retry?

When we reach a subexpression in the next iteration, we now have three ways
to proceed:

* **Blocked.** Its first action has already occurred here. Reject the attempt
  without starting the subexpression.
* **Fresh.** No earlier action inside the subexpression can prevent us from
  matching it here. Try it from scratch.
* **Marked.** The previous iteration consumed its last character inside this
  subexpression. Start matching it again, using the path to that action to
  check which actions, if any, are blocked as we proceed.

For example, after the preferred first iteration of `U` on `ab`:

```
Expression             Information for the next iteration
U = (a | ε) · R        Marked
a | ε                  Marked
a                      Marked
ε in (a | ε)           Fresh
R = ε | b              Blocked
```

The `a` consumed the last character, so the path passes through `U` and its
left operand to `a`. Even `a` itself is marked, although matching it again
is allowed at the new position. We never tried the left operand's `ε` on this
branch. We did make the choice in `R` just before `b`, and the input position
has not advanced since then. That blocks the choice in `R`, so we need not
classify `R`'s arms.

### Giving each expression a richer meaning

Recall that `s.Pos → Tree (Result s)` only describes how to match from scratch.
We now give each expression a meaning that also accepts a mark on a retry and
reports enough information at each success to prepare the next retry. We call
the evaluator `eval`. Its type, with `Meaning` expanded, is

```
eval : Expr → s.Pos → Mark → Tree (Hit s)
```

`eval e p m` starts matching expression `e` at input position `p`. If the first
action is blocked, the caller supplies `.fail` instead of calling `eval`. That
leaves just two cases for `m : Mark`: `none` for a fresh attempt and `some r`
for a marked one. The path `r : ConsumePath` uses `left` and `right` at binary
expressions and `here` at a character or character class. A group or loop has
only one child, so there is no step to record. In both `a · ε` and `a | ε`,
for example, the path to `a` is `.left .here`.

Each successful leaf carries a `Hit` describing this particular match:

* `stop` is the position where the match ended.
* `writes` lists the capture slot updates in order, including repeated updates.
* `last` is `some r` if the action at `r` consumed the last character of this
  match, or `none` if the match consumed no input.

The surrounding loop can use `stop` and `last` to retry the body and accumulate
capture updates across iterations. At the top level, `tree` starts with `none`
and keeps only `stop` and `writes` from each successful leaf.

## Starting a loop and continuing it

We describe `e*` as a choice between matching `e+` and stopping immediately.
To describe `e+`, we match `e` once and then decide how to finish the loop.
Call this remaining part the *tail*. Here is the structure of the choices,
leaving out the retry checks and capture updates for the moment:

```
plus(e) = match(e) >>= tail(e)
star(e) = choice(plus(e), stop with zero iterations)
tail(e) = choice(match(e) >>= tail(e), stop with the accumulated result)
```

Here `>>=` is `Tree.bind`: as in concatenation, substitute the continuation
at each successful leaf. `eval` starts a loop. `evalLoopTail` takes the result
of one or more accepted iterations and offers both ways to finish. Greedy
loops try another iteration first; lazy loops try stopping first.

Which choices count as the same action? Each iteration reuses the actions of
the body `e`. In addition, the loop has the following choices:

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

Why does sharing matter if the body always advances? Consider `(a*)+` on `aa`.
The inner star can consume both characters in one invocation. Now follow a
different branch: after consuming the first `a`, the inner star chooses to stop.
The outer plus then tries to start the same star again just before the second
`a`. With a shared choice, starting would repeat the action used to stop, and
nothing has advanced the input since then. This attempt fails. With separate
choices, the star could start again and consume the second `a`. The tree would
have an extra way to match `aa`, even though the preferred match here is the same.

Finally, distinguish two places where the repetition rule can reject an attempt:

* **Continuing a loop.** `evalLoopTail` can always stop with the accepted
  iterations. If the first iteration consumed nothing, starting the body again
  would repeat its first action. Otherwise we retry the body with the path to
  the body's last consuming action. Each success must advance past the position
  where we chose to repeat. This is why the empty match of `ε · R₂` in `V*`
  fails as a second iteration while its match of `b` succeeds.
* **Starting a loop again.** If the initial choice is separate, a marked star
  can still take the zero-iteration exit. If it tries the body instead, an
  empty match would require making the choice already used to stop the previous
  invocation at this position. A plus has the same restriction on its first
  body match but offers no zero-iteration exit.

For background on these choices, see
[Rust regex issue 779](https://github.com/rust-lang/regex/issues/779)
and [Go's treatment of star](https://go.dev/src/regexp/syntax/compile.go#L252).
We intend this semantics to agree with the repetition behavior of RE2, Rust's
`regex`, and Go's `regexp`. We have not proved that agreement.
-/

open Regex.NFA.Semantics.Backtracking (Tree)

@[expose] public section

namespace Regex.Data.Expr.Ordered

/-- The capture updates made along one successful branch, in the order they occurred.
Each pair `(slot, p)` records the input position `p` to store in `slot`.
Opening group `i` writes slot `2*i`; closing it writes slot `2*i+1`.

When a group matches several times, we keep every capture update. This lets us combine
successive matches by appending their lists, without having to know the previous
contents of any slot. -/
abbrev Writes (s : String) := List (Nat × s.Pos)

/-- What `tree` reports for one successful match: where to continue in the input
and which capture writes to apply. The starting position is already known to the caller.

For example, at position `p` a group that captures the empty string and a group
that we skip both leave us at `p`. The former records an opening and a closing
at `p`; the latter leaves the capture slots unchanged. -/
abbrev Result (s : String) := s.Pos × Writes s

/-- A path through the syntax of an expression to an action that consumes input.
We use it to remember which action consumed the last character of a match.
On a retry, the path and the syntax together tell us which actions are allowed.

At a concatenation or alternation, `left` and `right` tell us which child to
follow. At a group or loop there is only one possible child, so we need no step.
`here` identifies the character or character class that consumes input.

For example, in `U = (a | ε) · (ε | b)` the path to `a` is `.left (.left .here)`:
first take the left operand of the concatenation, then the left alternative.
Relative to `a | ε` the path to that same action is `.left .here`. Neither
wrapping `U` in a group nor repeating it changes the path. -/
inductive ConsumePath where
  | here | left (r : ConsumePath) | right (r : ConsumePath)

/-- What a caller needs to tell `eval` about earlier matches of this occurrence
when trying it at the current input position.

* `none`: match it from scratch. Actions outside this expression may still be blocked.
* `some r`: an earlier match of this occurrence ended here. The action at `r`
  consumed its last character. Check for actions performed here since then.

For instance, `some (.left .here)` tells us to check the right operand of `a · ε`
because we already matched it here. In `a | ε` the same mark leaves `ε` available.

If starting the expression would itself repeat an action, the caller already
knows the attempt must fail. It supplies `.fail` without passing a mark to `eval`. -/
abbrev Mark := Option ConsumePath

/-- `lhs m` gives the left child the path relative to it.
For example, when entering `a | ε` on a retry of `(a | ε) · (ε | b)`, we remove
the step that selected the left operand of the concatenation:
`lhs (some (.left (.left .here))) = some (.left .here)`.

If the right child consumed the last character, the left is fresh. In an alternation
we did not take it; in a concatenation we finished it before consuming that character. -/
def lhs : Mark → Mark | some (.left r) => some r | _ => none

/-- `rhs m` gives the right child the path relative to it: `some (.right r)`
becomes `some r`. If the path points elsewhere, there is no path to pass on.

Can we then try the right child from scratch? In an alternation, yes. In a
concatenation, if the left consumed the last character, we already entered the right child
at this position. The caller must reject that retry unless the left has since
advanced. `rhs` projects a path; the caller decides whether to enter. -/
def rhs : Mark → Mark | some (.right r) => some r | _ => none

/-- One successful match, with enough information for an enclosing expression
to continue matching or try another iteration.

* `stop` is the input position just after the match.
* `writes` lists the capture updates made by this match, in order.
* `last` identifies the action that consumed the last character of this match:
  `some r` gives its path relative to the expression. An empty match reports `none`.

For example, a match of `a · ε` reports `some (.left .here)`: matching `ε`
leaves `a` as the last consuming action. A group around `ε` reports `none` and still records
both capture writes. -/
structure Hit (s : String) where
  stop : s.Pos
  writes : Writes s := []
  last : Mark := none

variable {s : String}

/-- How to match an expression both from scratch and as part of a repetition.
For a fixed input string `s`, `f p m` tries the expression at position `p` with
mark `m` and returns the attempts in order of preference.

A surrounding loop needs two things that `tree` alone cannot provide. It must
be able to tell the body about an earlier iteration, and each successful branch
must tell it which action consumed the last character. The argument `m` and
the `Hit` at each successful leaf supply these two pieces of information. -/
abbrev Meaning (s : String) := s.Pos → Mark → Tree (Hit s)

/-- `choice g a b` orders the two ways to proceed in a loop. `a` tries an
iteration and `b` stops. A greedy loop (`g = true`) tries `a` first; a lazy
loop tries `b` first.

Keep both branches. If the rest of the expression fails after the preferred
match, `Tree.bind` still lets us try the other branch. For example, in `a* · a`
on `a`, the greedy star first takes the character, but must give it up for the
final `a` to match. -/
def choice (g : Bool) (a b : Tree (Hit s)) := if g then Tree.fork a b else Tree.fork b a

/-- `evalLoopTail g body x` builds the tree of ways to finish a loop that has
already accepted at least one iteration. We can stop with the accumulated match
`x` or try another iteration of `body`. The flag `g` determines which we try first.

## What we know when we reach this choice

On calls from `eval` and the recursive calls below, `body` is the meaning of
the repeated expression. `x.stop` is where the last accepted iteration ended,
and `x.last` identifies its last consuming action, if any. `x.writes` contains the
capture updates of **all** iterations accepted so far in this invocation of the loop.

We have reached the repeat-or-stop choice without having made it yet at `x.stop`
on this branch. This is why stopping with `.done x` is always available. Choosing
to repeat uses that same choice at `x.stop` before we try the body.

## Can we start another iteration?

If `x.last = none`, we got here by accepting an empty first iteration. We already
started the body at `x.stop`, so starting it again would repeat its first action.
Only the repeat branch fails. For example, this is how `ε*` can stop after one
empty iteration without ever evaluating `ε` a second time on that branch.

If `x.last = some r`, we started the body at an earlier position. We may try it
again at `x.stop`, passing `some r` so that the body can check for actions it
performed here after consuming the last character of the previous iteration.

## Can we accept a successful body match?

For `(a | ε)+` on `a`, suppose the first iteration consumed `a`. At the end of
the input we choose to repeat. The body can still match `ε`, but accepting it
would require the loop to choose again at the end of the input. We replace that
success with `.fail`. The option of stopping after `a` remains available.

A match `y` that advances the input makes the choice available again. Append
`y.writes` to the accumulated capture updates and continue from `y.stop` with `y.last`.
The same condition `x.stop < y.stop` that permits this next choice also ensures
that each recursive call has less input left to consume. -/
def evalLoopTail (g : Bool) (body : Meaning s) (x : Hit s) : Tree (Hit s) :=
  let again := match x.last with
    -- The first iteration started and ended here. Starting the body again
    -- would repeat its first action, so we fail without calling `body`.
    | none => Tree.fail
    -- The last iteration started earlier. Retry from the beginning of the
    -- body, using `r` to check actions after its last consuming action.
    | some r => (body x.stop (some r)).bind fun y =>
      -- We chose to repeat at `x.stop`. If `y` ends there too, accepting it
      -- would make us choose again at the same position. Reject just that leaf.
      -- Advancing also leaves less input for the recursive call.
      if _h : x.stop < y.stop then
        -- Only `y.last` matters for the next retry, but we keep the capture
        -- updates of every accepted iteration.
        evalLoopTail g body { y with writes := x.writes ++ y.writes }
      else .fail
  -- Even if every attempt to repeat fails, we can still stop with `x`.
  choice g again (.done x)
termination_by x.stop
decreasing_by exact _h

/-- `atom ok p m` tries to consume one character at `p`. It fails at the end of
the input or if the character fails `ok`. Otherwise it advances one character,
leaves the capture slots unchanged, and reports `some .here`.

Why can we ignore `m`? In `a*` on `aa`, consuming the first `a` brings us to
the second with mark `some .here`. The marked action occurred at the first `a`.
Testing the second performs the same action at a new position, which the rule allows. -/
def atom (ok : Char → Bool) : Meaning s := fun p _ =>
  if h : p ≠ s.endPos then
    if ok (p.get h) then .done ⟨p.next h, [], some .here⟩ else .fail
  else .fail

/-- `eval e p m` tries to match `e` starting at input position `p`, using `m`
to account for earlier actions on this branch. It builds an ordered tree of
attempts. Expanding `Meaning` gives the type

```
eval : Expr → s.Pos → Mark → Tree (Hit s)
```

## What the caller supplies

Start at the beginning of `e` on every call. With `none`, try it from scratch.
With `some r`, an earlier match of this occurrence ended at `p`. The action at
`r` consumed its last character. As we descend through `e`, use `r` to decide
which actions we would repeat at `p`. The path tells us what to check, not
where to resume matching.

On calls reachable from `tree`, the caller has already rejected any attempt
to repeat the entry action itself. It also supplies a path only when it fits
`e`. The type alone permits `eval .epsilon p (some .here)`, for example, but
`ε` could never have consumed a character.

## What a successful branch tells the caller

For every successful leaf `x`, `x.writes` records this match's capture writes.
To decide what we may try next, consider whether this branch moved past `p`:

* **It stayed at `p`.** Then `x.stop = p` and `x.last = none`. We already
  entered `e` here, so we cannot enter it again at `p` on this branch. All
  restrictions outside `e` still apply. In `l · r`, for instance, if `l`
  matches without advancing, we must still check what the previous iteration
  did in `r` before trying it.
* **It advanced.** Then `p < x.stop` and `x.last = some r` for the last consuming action
  of this match. A later retry of `e` at `x.stop` can use that path. Actions
  outside `e` that preceded this call took place at earlier positions, so none
  of them can prevent the caller from continuing here. In `l · r`, once `l`
  has advanced, we can try `r` from scratch.

These are the only two cases. Different successes in the same tree can give
different answers: `Tree.bind` applies the continuation to each one separately. -/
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
        -- For example, after `(a | ε) · $` matches the final `a`, a retry
        -- via `ε` fails here even though `$` would still hold.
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
        -- the `ε` arm can match on a retry after `a`, but closing here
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
        -- Can we now choose whether to repeat? On a marked retry, we used
        -- that choice to stop at `p` last time. An empty body brings us
        -- straight back to it. On a fresh call, an empty first match can
        -- reach this choice for the first time, as in `ε*`.
        if x.stop = p ∧ m.isSome then .fail else
        evalLoopTail g (eval a) x
      -- A plus must take the body. A star can also stop without entering
      -- it. When the initial choice is separate, this exit is available
      -- even if `take` fails at the repeat-or-stop choice above.
      if req then take else choice g take (.done ⟨p, [], none⟩)

/-- `tree e p` tries to match `e` starting exactly at `p`. It begins with a fresh
attempt and leaves all choices in priority order, including failed branches and
multiple successes with the same result.

Once the whole expression has matched, no enclosing loop needs to retry it.
We can therefore keep just the stopping position and capture writes from each
`Hit`. Use `(tree e p).first` for the preferred result or `(tree e p).leaves`
for all successes in order. -/
def tree (e : Expr) (p : s.Pos) : Tree (Result s) :=
  (eval e p none).bind fun x => .done (x.stop, x.writes)


end Regex.Data.Expr.Ordered