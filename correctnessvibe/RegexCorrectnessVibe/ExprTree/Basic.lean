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

The difficulty is deciding what we may try again when a loop repeats. We give each
expression a meaning that works both on a first attempt and on a retry. The only
extra information we pass on a retry is **where in the expression the previous
match read its last character**. The syntax tells us how to use that information.
We need no execution cursor, stack of frames, visited set, or fuel.

## Reading the tree

`Tree.fail` is a failed attempt, `Tree.done x` a success, and `Tree.fork l r` a
choice that prefers `l` to `r`. `Tree.leaves` lists successes in priority order.
`Tree.first` returns the first such success, or `none` if there is no success.

The search tree is not a copy of the syntax tree. Alternation makes a fork.
Concatenation uses `Tree.bind`: replace each successful leaf of the left tree
with the tree for the right operand starting where the left match ended. Keep
every failure and fork. This tries all continuations of a preferred prefix
before falling back to the next prefix. A group wraps the body's writes with
its own opening and closing writes. Greediness orders the branches of a choice;
it does not compare the lengths of all successful matches.

## Why restrict retries?

For every natural number n, `ε*` has a derivation with n empty iterations.
This poses no problem when asking whether a derivation exists. But a greedy
search that always tries one more iteration first would never reach an exit.
The choice of how to prevent this affects both captures and match priority.

ECMAScript, as formalized in [Linden](https://doi.org/10.1145/3776710), rejects
an *optional* iteration that consumes no input. Thus `*` may take zero iterations
but may not count an empty match as one iteration. The mandatory first iteration
of `+` may be empty.

Here we target the repetition behavior of C++ RE2, Rust's `regex`, and Go's
`regexp`. We express the policy as follows: **on one branch of the search, do
not perform the same syntactic action twice at the same input position**.
For example, choosing between alternatives counts as one action, regardless of
which alternative we take. The restriction is local to the branch. Trying the
left alternative does not impose any new restriction on its sibling. Once we
read a character, all actions so far took place at earlier input positions and
can no longer block us.

Consider the greedy pattern `()*`, where `()` captures the empty string.
ECMAScript takes zero iterations and leaves the group unset. Here the first
iteration succeeds and captures the empty string. Trying to enter the body
again would revisit its opening at the same position, so that attempt fails.
We can still stop after one iteration. The zero-iteration success is also in
the tree, with lower priority and no writes. Even for `ε*`, where the writes
agree, these are two distinct leaves.

## What counts as the same action?

To apply the repetition rule, we need to identify an action across iterations.
An action belongs to a particular occurrence of an expression in the syntax.
In `a · a`, the two occurrences of `a` give us two different reads. In `a*`,
every iteration uses the same read. It can match several characters in a row
because each time it succeeds, the input position advances.

Here are the actions to consider when matching each form of expression:

* `∅` fails immediately. `ε` succeeds without moving past any input.
* An anchor tests a condition at the current position without advancing.
* A character or character class tests the next character and consumes it on success.
* `l | r` makes one choice, then matches the chosen operand.
* `l · r` matches `l`, then `r`. Concatenation adds no action of its own.
* A capture group records where it opens, matches its body, then records where
  it closes. Opening and closing are separate actions.
* `e+` matches `e`, then chooses whether to repeat or stop after each iteration.
* `e*` also lets us choose whether to start at all. The last section explains
  when this initial choice and the choice after an iteration count as one action.

In particular, choosing `ε` and choosing `b` in `ε | b` are two outcomes of
**one action**. If we chose `ε` in one iteration, can we come back in the next
iteration and choose `b` instead? That depends on whether we have moved past
the position where we made the choice.

## Can we match each iteration from scratch?

Suppose the body of a loop has just matched. Can we find the possible next
iterations simply by matching the body from where the previous match ended?
Consider the greedy repetition `U*` on `ab`, where

```
R = ε | b
U = (a | ε) · R
```

Parentheses here and below group expressions without capturing. Follow the
preferred first iteration: choose `a` on the left, read it, then choose `ε`
in `R`. We are now just before `b`. Compare two ways to start `U` here:

* **Start a new search at `b`.** The `a` fails, so we take `ε` on the left.
  In `R` we can match `ε` or, as a second possibility, read `b`.
* **Try the next iteration at `b`.** We can still choose `ε` on the left:
  we chose between `a` and `ε` before reading `a`. But we made the choice
  in `R` *after* reading `a`, right where we are now. The repetition rule forbids
  making it again. This attempt fails before we try either arm of `R`.

So `U*` first matches just `a`. It can match `ab` by going back to the first
iteration and choosing `b` there, but stopping after the preferred first
iteration comes first. A rule that merely required the next iteration to read
at least one character would have let us read `b` in that iteration instead.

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

Now try `V*` on `ab`. As before, the first iteration reads `a` and takes the
empty alternative in `R₁`. The second iteration takes the other arm of `V`.
This time we reach `R₂`, whose choice we have not yet made. Its `ε` would
bring us back to the repeat-or-stop choice without advancing, so that attempt
fails. We can still try `b` in `R₂`, and it succeeds. Thus `V*` first matches
`ab`, whereas `U*` first matches `a`.

Any operation on the two identical body meanings above would give identical
results. It could not even predict the first match of both stars correctly.
We therefore give each body a richer meaning: it must also tell us how to
match it again subject to restrictions from the previous iteration.

## What do we need to remember between iterations?

One way to enforce the rule would be to remember every action performed at
the current position on this branch. Before performing an action, check whether
we have already performed it here. If so, that attempt fails. We say the action
is *blocked*. Whenever we read a character, we can forget the whole record:
we have moved to a position we have not visited on this branch.

Instead of keeping that record, consider what the previous iteration tells us
when we are about to try a particular subexpression again. We use three cases:

* **Blocked.** We already performed the action that starts this subexpression
  at this position. The rule forbids even starting it again, so the caller
  returns a failed branch without evaluating the subexpression.
* **Fresh.** We need no information from the previous iteration to match this
  subexpression. We can try it from scratch. Actions elsewhere in the loop
  may still be blocked.
* **Marked.** The previous iteration read its last character inside this
  subexpression. We can start it again, but actions performed inside it after
  that read may be blocked. We remember where the read occurred so that we can
  check for those actions as we go.

For example, just before the second iteration of `U` on `ab`, we have:

```
U = (a | ε) · R       marked
    a | ε             marked
        a             marked
        ε             fresh
    R = ε | b         blocked
```

The last read was the `a`, so we mark `U`, its left operand, and the `a`
itself. The left `ε` is fresh: we did not take it. The choice on the right
is blocked because we made it just before `b`. We need not classify its arms.
If we reach that choice without reading, neither arm is accessible. If we
read first, both arms are fresh at the new position.

## Why is the last read enough?

We need to decide whether the next action is allowed, not reconstruct every
action of the previous iteration. How can the location of one read tell us
which actions to check? Compare two expressions that just matched `a`:

```
a · ε       We read a, then matched ε at the new position.
a | ε       We chose the left arm, then read a. We never matched ε.
```

In both cases the last read was in the left child. The **syntax** tells us
what had to happen next. In the concatenation the right operand is blocked.
In the alternation it is fresh, and we can choose again because the choice
preceded the read. Here the alternation is marked even though no action inside
it is blocked. The read itself took place at the earlier position too.

The same reasoning works as we descend through a larger expression. Follow
the child containing the last read and apply the same question there. For
everything outside that child, the parent tells us what we need to know:

* In an alternation, the other arm is fresh. In a concatenation, if the read
  was on the right, the left ran before it and is fresh. If the read was on
  the left, the right must have matched without reading and its entry is blocked.
  This is the reasoning that rules out a second visit to `R` in `U`.
* A group opened before the read and closed after it. We can open it again,
  but if its body now matches without reading, we cannot close it here again.
* A loop that finished after reading in its body must have chosen to stop
  after the last read. We account for that choice as described below.

We can lose information safely. In `a · (ε | ε)` we cannot tell which `ε`
matched. Either way the choice itself is blocked, so we will never need to
know which arm it took at this position.

`ConsumePath` records just the steps needed to find the read in the syntax:
`left` or `right` at each binary expression, and `here` at a character or
character class. Groups and loops have just one child, so we know which way
to go without recording a step. The path for `a` in both examples above is
`.left .here`. This is a location in the expression, not in the input.

This gives us the extra argument of `eval e p m`. Once the caller has ruled
out a blocked entry, `m : Mark` is either `none` for a fresh attempt or
`some r` for a marked one with read path `r`. In both cases we start at the
beginning of `e` at input position `p`. To supply the path for a later retry,
we record the last read of each successful match in its `Hit`.

## Starting a loop and continuing it

We describe `e*` as a choice between matching `e+` and stopping immediately.
To describe `e+`, we match `e` once and then decide how to finish the loop.
Call this remaining part the *tail*. Here is the structure of the choices,
leaving out the retry checks and capture writes for the moment:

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

* **`e+`** has one choice, made after each iteration: repeat or stop. There
  is no choice before the first match of `e`.
* **`e*` with `e.mustConsume = false`** has two distinct choices: whether to
  start, and whether to repeat. If they were the same, an empty first match
  would revisit the initial choice before we could stop. We would lose the
  preferred one-iteration capture in `()*`.
* **`e*` with `e.mustConsume = true`** uses one choice both at the start and
  after each iteration. Every successful body match advances, so it cannot
  return to that choice at the same position. Sharing the choice is part of
  the policy we model. Progress alone does not require sharing. `mustConsume`
  is conservative: `false` does not guarantee that an empty match exists.

Now apply the repetition rule to the tail. Stopping always keeps the result
so far. If the first iteration read nothing, we already entered the body here,
so the repeat branch fails before trying it. Otherwise we can retry the body
with its last read marked. We just chose to repeat, so an empty body match
would return to that same choice at the same position. Only that attempt
fails: in `V` above, we can still try `b` after rejecting `ε` in `R₂`.
A match that advances lets us make the choice again at the new position.

Starting a loop again inside an outer repetition is different from continuing
it. In `(a*)+` on `aa`, after reading one `a` the inner star can choose to
continue and read the second `a`. If it stops instead, the outer plus cannot
start that star again here: starting would reuse the very choice used to stop.
Neither trying the body nor taking the zero-iteration exit is available.

In `((a | ε)*)+` the inner star has a separate initial choice. On re-entry
it can take the zero-iteration exit or try its body again. If the body reads
`a`, it can reach the repeat-or-stop choice at a new position. If the body
matches `ε`, it reaches the choice already used to stop and fails there.
The same check applies when re-entering a plus, which must try its body.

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

When a group matches several times, we keep every write. This lets us combine
successive matches by appending their lists, without having to know the previous
contents of any slot. -/
abbrev Writes (s : String) := List (Nat × s.Pos)

/-- What `tree` reports for one successful match: where to continue in the input
and which capture writes to apply. The starting position is already known to the caller.

For example, at position `p` a group that captures the empty string and a group
that we skip both leave us at `p`. The former records an opening and a closing
at `p`; the latter contributes no writes. -/
abbrev Result (s : String) := s.Pos × Writes s

/-- A path from an expression to the leaf that read a character. On a retry we
follow this path to decide whether the next action is allowed, without having
to reconstruct every action that followed the read.

At a concatenation or alternation, `left` and `right` tell us which child to
follow. At a group or loop there is only one possible child, so we need no step.
`here` identifies the character or character class that performed the read.

For example, in `U = (a | ε) · (ε | b)` the path to `a` is `.left (.left .here)`:
first take the left operand of the concatenation, then the left alternative.
Relative to `a | ε` the same read is `.left .here`. Wrapping `U` in a group or
repeating it leaves the path unchanged, however many times we read that `a`. -/
inductive ConsumePath where
  | here | left (r : ConsumePath) | right (r : ConsumePath)

/-- What a caller needs to tell `eval` about earlier matches of this occurrence
when trying it at the current input position.

* `none`: match it from scratch. Actions outside this expression may still be blocked.
* `some r`: an earlier match of this occurrence finished here after reading its
  last character at `r`. Use the syntax and `r` to check whether the retry would
  repeat any actions performed here after that read.

For instance, `some (.left .here)` tells us to check the right operand of `a · ε`
because we already matched it here. In `a | ε` the same mark leaves `ε` available.

If starting the expression would itself repeat an action, the caller already
knows the attempt must fail. It supplies `.fail` without passing a mark to `eval`. -/
abbrev Mark := Option ConsumePath

/-- `lhs m` gives the left child its part of the parent's last-read path.
For example, when entering `a | ε` on a retry of `(a | ε) · (ε | b)`, we remove
the step that selected the left operand of the concatenation:
`lhs (some (.left (.left .here))) = some (.left .here)`.

If the last read was on the right, the left is fresh. In an alternation we did
not take it; in a concatenation we finished it before that read. -/
def lhs : Mark → Mark | some (.left r) => some r | _ => none

/-- `rhs m` gives the right child the path relative to it: `some (.right r)`
becomes `some r`. If the last read was elsewhere, there is no path to pass on.

Can we then try the right child from scratch? In an alternation, yes. In a
concatenation, a last read on the left means we already entered the right child
at this position. The caller must reject that retry unless the left has since
read a character. `rhs` projects a path; the caller decides whether to enter. -/
def rhs : Mark → Mark | some (.right r) => some r | _ => none

/-- One successful match, with enough information for an enclosing expression
to continue matching or try another iteration.

* `stop` is the input position just after the match.
* `writes` lists the capture updates made by this match, in order.
* `last` tells us what this match read. It is `none` if the match consumed no
  input, or `some r` if its last read was at path `r` relative to the expression.

For example, a match of `a · ε` reports `some (.left .here)`: matching `ε`
leaves `a` as the last read. A group around `ε` reports `none` and still records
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
must tell it where that branch read its last character. The argument `m` and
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
and `x.last` describes the last read of that iteration. `x.writes` contains the
writes of **all** iterations accepted so far in this invocation of the loop.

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
performed here after its last read.

## Can we accept a successful body match?

For `(a | ε)+` on `a`, suppose the first iteration read `a`. At the end of the
input the body can still match `ε`. But accepting that match would bring us back
to the choice we just made to repeat, at exactly the same position. We replace
that success with `.fail`. We can still stop with the original match of `a`.

A match `y` that advances the input makes the choice available again. Append
`y.writes` to the accumulated writes and continue from `y.stop` with `y.last`.
The same condition `x.stop < y.stop` that permits this next choice also ensures
that each recursive call has less input left to read. -/
def evalLoopTail (g : Bool) (body : Meaning s) (x : Hit s) : Tree (Hit s) :=
  let again := match x.last with
    -- The first iteration started and ended here. Starting the body again
    -- would repeat its first action, so we fail without calling `body`.
    | none => Tree.fail
    -- The last iteration started earlier. Retry from the beginning of the
    -- body, using `r` to check the actions that followed its last read.
    | some r => (body x.stop (some r)).bind fun y =>
      -- We chose to repeat at `x.stop`. If `y` ends there too, accepting it
      -- would make us choose again at the same position. Reject just that leaf.
      -- Advancing also leaves less input for the recursive call.
      if _h : x.stop < y.stop then
        -- The next retry depends on the last read of `y`, but the eventual
        -- match must include the writes of every accepted iteration.
        evalLoopTail g body { y with writes := x.writes ++ y.writes }
      else .fail
  -- Even if every attempt to repeat fails, we can still stop with `x`.
  choice g again (.done x)
termination_by x.stop
decreasing_by exact _h

/-- `atom ok p m` tries to read one character at `p`. It fails at the end of
the input or if the character fails `ok`. Otherwise it advances one character,
records no capture writes, and reports `some .here` as the last read.

Why can we ignore `m`? In `a*` on `aa`, the first read brings us to the second
`a` with mark `some .here`. The read itself took place at the first `a`. Testing
the second one performs the same action at a new position, which the rule allows. -/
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
With `some r`, an earlier match of this occurrence ended at `p` and read its
last character at `r` inside `e`. As we descend through `e`, use `r` to decide
which actions we would repeat at `p`. The path tells us what to check, not
where to resume matching.

On calls reachable from `tree`, the caller has already rejected any attempt
to repeat the entry action itself. It also supplies a path only when it fits
`e`. The type alone permits `eval .epsilon p (some .here)`, for example, but
`ε` could never have read a character.

## What a successful branch tells the caller

For every successful leaf `x`, `x.writes` records this match's capture writes.
To decide what we may try next, consider whether this branch moved past `p`:

* **It stayed at `p`.** Then `x.stop = p` and `x.last = none`. We already
  entered `e` here, so we cannot enter it again at `p` on this branch. All
  restrictions outside `e` still apply. In `l · r`, for instance, if `l`
  matches without reading, we must still check what the previous iteration
  did in `r` before trying it.
* **It advanced.** Then `p < x.stop` and `x.last = some r` for the last read
  of this match. A later retry of `e` at `x.stop` can use that path. Actions
  outside `e` that preceded this call took place at earlier positions, so none
  of them can prevent the caller from continuing here. In `l · r`, once `l`
  has read a character, we can try `r` from scratch.

These are the only two cases. Different successes in the same tree can give
different answers: `Tree.bind` applies the continuation to each one separately. -/
def eval : Expr → Meaning s
  | .empty => fun _ _ => .fail
  -- Neither ε nor an anchor reads a character, so neither can inherit a
  -- last-read path. Once the caller lets us try an anchor, only its test
  -- can fail. Both forms leave the input position unchanged on success.
  | .epsilon => fun p _ => .done ⟨p, [], none⟩
  | .anchor a => fun p _ => if a.test p then .done ⟨p, [], none⟩ else .fail
  | .char c => atom (· == c)
  | .classes cs => atom (fun c => decide (c ∈ cs))
  -- We chose an arm before the previous last read, so we may choose again
  -- at `p`. Only the arm we took can inherit a path. In `V` above, a read
  -- in the left arm therefore leaves the copy of `R` on the right fresh.
  | .alternate a b => fun p m => .fork
      -- A read in either arm needs one more path step when reported to the
      -- parent. An empty match has no path to extend.
      ((eval a p (lhs m)).bind fun x => .done { x with last := x.last.map .left })
      ((eval b p (rhs m)).bind fun x => .done { x with last := x.last.map .right })
  -- Start with `a`. If the previous last read was in `b`, we finished
  -- `a` before that read, so `lhs m` lets us try `a` from scratch.
  | .concat a b => fun p m =>
      (eval a p (lhs m)).bind fun x =>
        -- Can we start `b`? If the previous last read was in `a`, we must
        -- have matched `b` without reading at `p`. If `a` leaves us at `p`
        -- this time, starting `b` would repeat its first action.
        -- For example, after `(a | ε) · $` matches the final `a`, a retry
        -- via `ε` fails here even though `$` would still hold.
        if x.stop = p ∧ (lhs m).isSome then .fail else
        -- If `a` read nothing, any earlier restrictions inside `b` still
        -- apply. Recover them from `m`: `x.last` only describes `a` this
        -- time. If `a` advanced, we can start `b` from scratch.
        (eval b x.stop (if x.stop = p then rhs m else none)).bind fun y =>
          -- A read in `b` follows every read in `a`. Otherwise keep the
          -- last read in `a`, as in `a · ε`. Keep both write lists
          -- in order, even when one operand matched without reading.
          .done ⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩
  -- We opened the group before the previous last read, so we may open it
  -- again at `p`. The path already describes the body: there is only one child.
  | .group tag a => fun p m =>
      (eval a p m).bind fun x =>
        -- Can we close the group? With a mark, we already closed it at
        -- `p` after the last read. In `group 1 (a | ε)`, for example,
        -- the `ε` arm can match on a retry after `a`, but closing here
        -- would repeat that action. A read moves us past the old close.
        if x.stop = p ∧ m.isSome then .fail else
        -- Record the opening before the body's writes and the close
        -- after them. Writing a slot more than once is allowed.
        .done { x with writes := (2*tag,p) :: x.writes ++ [(2*tag+1,x.stop)] }
  | .loop req g a => fun p m =>
      -- Can we start this loop again? A star whose body passes `mustConsume`
      -- uses the same choice to start and to repeat. With a mark, we already
      -- made that choice to stop at `p`. Even choosing zero iterations now
      -- would repeat the choice, so neither branch is available.
      if !req && a.mustConsume && m.isSome then .fail else
      -- Try the first iteration of this call. On re-entry, the body's last
      -- read is also the loop's last read, so we pass the same path to `a`.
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