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
with the tree for the right operand at that leaf's endpoint. Keep every failure
and fork. This tries all continuations of a preferred prefix before falling back
to the next prefix. A group wraps the body's writes with its own opening and
closing writes. Greediness orders the branches of a choice; it does not compare
the lengths of all successful matches.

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

## Why ordinary match trees are not enough

In the following expressions, parentheses only group syntax. Each occurrence
of `R` stands for a separate copy of its definition.

```
R = ε | b
U = (a | ε) · R
V = (a · R) | (ε · R)
```

At any starting position, `tree U` and `tree V` give the same tree: binding
`R` to the fork for `a | ε` puts a copy of the right tree on each successful
branch, exactly as in `V`. Yet on `ab` the greedy stars give different results:

```
       endpoints in priority order    first match
U*     [1, 2, 0, 0]                   a
V*     [2, 1, 2, 0, 0]                ab
```

Follow the preferred first iteration in each case. We read `a` and choose `ε`
in `R` at position 1. On the next iteration `a` fails, so we try the empty
left operand of a concatenation. In `U` we would now make the very same choice
in `R` again at position 1. Even choosing `b` instead of `ε` would repeat the
choice itself. The attempt fails before we try either alternative. Stopping
after the first iteration therefore wins. The later endpoint 2 comes from
backtracking to the first iteration and choosing `b` there instead.

In `V` the second iteration can enter the `R` in the other arm. It is a different
occurrence and can read `b`. Repeating a body reuses its syntax; copying a term
into two arms does not. The distinction disappears in `tree U` and `tree V`.
So even the entire function `s.Pos → Tree (Result s)` for a body does not tell
us how to compute the first match of its star. Merely requiring later iterations
to advance would miss the distinction too: reading `b` would advance in both.

## What the last read tells us

After a consuming success, only actions *after* the last read can still block a
retry. Imagine walking up the syntax from the leaf that read the last character:

```
           concat
          /      \
       group      R
         |
     alternate
       /   \
      a     b
```

Suppose `a` was the last read. We chose the left alternative and opened the
group before reading `a`. We must then have closed the group and matched `R`
without consuming anything. On a retry we may choose again, but we cannot close
the group again at that position or enter that occurrence of `R` there.

We cannot reconstruct the whole path, nor do we need to. In `a · (ε | ε)`,
for instance, the last read does not identify which `ε` succeeded. Either way,
the choice at the entrance to the right operand blocks access to both arms.
If the retry reads a character before reaching that choice, neither history
matters any longer. This is why the path **to the read**, rather than a record
of every action **after the read**, suffices.

## Retrying a subexpression

At a given input position, distinguish three cases for a particular occurrence
of `e` on the current branch:

* **Blocked**: we have already passed its entry here. The caller supplies
  `.fail` instead of calling `eval e`. No value of `Mark` represents this case.
* **Fresh**: there is no carried restriction inside `e`. Call `eval e p none`.
  Actions outside `e` may still be blocked.
* **Marked**: we may enter `e`, but an earlier consuming match of this occurrence
  ended here. Call `eval e p (some r)`, where `r` locates its last read inside `e`.
  We start at the entry, not at `r`. An action inside `e` may fail immediately.

These descriptions are local. In the retry of `U` above, `U` and its left operand
are marked, the `ε` in that operand is fresh, and the right operand is blocked.
The evaluator derives these facts as it descends the syntax.

The input mark and a successful leaf's `last` use the same type in different
ways. The input describes what we inherit. The output reports only what this
call read. In particular, `last = none` does **not** mean “retry fresh”:

* An empty success leaves the entry blocked at the same position and preserves
  all restrictions outside the subexpression.
* A consuming success leaves the subexpression marked at its new endpoint and
  clears all earlier restrictions outside it. Its caller may of course perform
  new actions at that endpoint.

## Starting a loop and continuing it

The `loopConcat` rule of `Expr.Captures` describes one body match followed by
an optional repetition. For ordered matching we distinguish starting a star
from deciding whether to continue a repetition already under way. Schematically,
with marks, progress checks and writes left implicit:

```
plus(e) = match(e) >>= tail(e)
star(e) = choice(plus(e), stop with zero iterations)
tail(e) = choice(match(e) >>= tail(e), stop with the accumulated result)
```

Here `>>=` substitutes a continuation at each success. `eval` handles entry;
`evalLoopTail` handles the tail. The two choices above offer similar alternatives,
but whether they count as the *same choice* matters on a retry.

* For `+` there is no initial choice. We must try the body.
* For `*` with `e.mustConsume = false`, treat entry as an optional `e+`.
  Choosing to start and choosing to continue are distinct. Otherwise an empty
  first match would immediately revisit the initial choice, losing the preferred
  one-iteration capture in `()*`.
* For `*` with `e.mustConsume = true`, we use the same choice at entry and after
  each iteration. A successful body necessarily advances, so the initial attempt
  cannot return to that choice at the same position. Sharing is a convention of
  this matching policy, not a consequence of progress alone. `mustConsume` is
  conservative: `false` does not guarantee an empty match.

For example, in `(a*)+` on `aa`, after reading one `a` the inner star can
continue and read the second `a`. If it stops instead, the outer plus cannot
start that same star again here: the choice it needs was just used to stop.
In `((a | ε)*)+` the inner star has a separate initial choice. It can start
again and read the second `a`. Thus the latter tree has two ways to reach
endpoint 2 where the former has one.

For background on priority in nullable stars, see
[Rust regex issue 779](https://github.com/rust-lang/regex/issues/779) and
[Go's treatment of star](https://go.dev/src/regexp/syntax/compile.go#L252).
These examples motivate the policy, not a claim of equivalence to other engines.
-/

open Regex.NFA.Semantics.Backtracking (Tree)

@[expose] public section

namespace Regex.Data.Expr.Ordered

/-- Capture writes in execution order. Each pair is a slot number and an input
position. Keep repeated writes, even to the same slot at the same position. -/
abbrev Writes (s : String) := List (Nat × s.Pos)

/-- The endpoint and capture writes of one successful match. -/
abbrev Result (s : String) := s.Pos × Writes s

/-- A path to a character or character-class leaf, relative to an expression.
`here` names the leaf itself. `left` and `right` descend through concatenation
or alternation. Groups and loops have only one child and add no step.

For `U = (a | ε) · (ε | b)`, the path to `a` is `.left (.left .here)`.
This locates a read in the syntax, not a position in the input or a place to
resume execution. The type does not check that a path fits a given expression. -/
inductive ReadPath where
  | here | left (r : ReadPath) | right (r : ReadPath)

/-- As input, `none` means fresh and `some r` carries a local retry constraint.
A blocked entry never reaches `eval`. As output, `none` means no character was
read in this call. Only actual reads have paths: `some (.left .here)` is a
mark, but an empty match does not acquire a left or right prefix. -/
abbrev Mark := Option ReadPath

/-- Strip one left step. A read elsewhere imposes no constraint inside the left child. -/
def lhs : Mark → Mark | some (.left r) => some r | _ => none

/-- Strip one right step. The caller must first rule out a blocked right entry:
`rhs` alone cannot distinguish that case from a fresh right child. -/
def rhs : Mark → Mark | some (.right r) => some r | _ => none

/-- A successful match ending at `stop`, with its ordered `writes` and the path
of its `last` read, if any. An empty match can still write captures. -/
structure Hit (s : String) where
  stop : s.Pos
  writes : Writes s := []
  last : Mark := none

variable {s : String}

/-- The meaning of an expression takes a starting position and a local input mark.
Keeping `last` on each success lets a surrounding loop retry its body. -/
abbrev Meaning (s : String) := s.Pos → Mark → Tree (Hit s)

/-- Order the attempt `a` and the exit `b`. Greedy tries `a` first, lazy tries
`b` first. Both branches remain in the tree, even when one is `.fail`. -/
def choice (g : Bool) (a b : Tree (Hit s)) := if g then Tree.fork a b else Tree.fork b a

/-- `evalLoopTail g body x` builds the tree of ways to finish a repetition after at least
one iteration has been accepted. It always offers the option of stopping with `x`.

On calls made by `eval` and the recursive calls below:

* `body` is the meaning of the repeated expression. `x.stop` is the endpoint
  of the most recently accepted iteration, and `x.last` describes its reads.
* `x.writes` accumulates the writes of **all** accepted iterations of this loop
  invocation, in order. No discarded attempt contributes writes.
* The repeat-or-stop choice is available at `x.stop`. Taking the repeat branch
  uses that choice before we try the body, so we may not return to it at the
  same position.

If `x.last = none`, the first accepted iteration was empty. We already entered
the body here. Otherwise we may retry it with the last read as its input mark.
A successful body match is not necessarily an accepted iteration: for `(a | ε)+`
on `a`, after reading `a` the body can still succeed via `ε` at end of input.
That leaf becomes `.fail` because it returns to the same choice. The separate
stop branch still gives us the match of `a`. -/
def evalLoopTail (g : Bool) (body : Meaning s) (x : Hit s) : Tree (Hit s) :=
  let again := match x.last with
    -- Block the repeat branch before calling the body. Keep the exit below.
    | none => Tree.fail
    | some r => (body x.stop (some r)).bind fun y =>
      -- Only a read makes the choice available again. Strict progress also
      -- decreases the amount of input remaining in the recursive call.
      if _h : x.stop < y.stop then
        -- Keep the new endpoint and last read, but append to the entire write history.
        evalLoopTail g body { y with writes := x.writes ++ y.writes }
      else .fail
  choice g again (.done x)
termination_by x.stop
decreasing_by exact _h

/-- Test and consume one character. Even with `some .here`, the earlier read
was attempted *before* advancing to `p`, not at `p`. We can test again here.
A successful read clears the old restrictions and supplies a new `.here`. -/
def atom (ok : Char → Bool) : Meaning s := fun p _ =>
  if h : p ≠ s.endPos then
    if ok (p.get h) then .done ⟨p.next h, [], some .here⟩ else .fail
  else .fail

/-- `eval e p m` builds the ordered tree of attempts to match `e` from its entry
at input position `p`, subject to the local restrictions described by `m`.
The expanded type is `Expr → s.Pos → Mark → Tree (Hit s)`.

On calls reachable from `tree`, the caller has ruled out a blocked entry.
`none` means fresh inside `e`. With `some r`, an earlier match of this occurrence
ended at `p` with its last read at `r`. Actions after that read may block a retry.
This is a calling convention, not a type restriction: for example, `some .here`
is a well-typed but unreachable input mark for `ε`.

For each successful leaf `x`, `x.writes` records this match's writes and:

* `x.stop = p` iff `x.last = none`. Even a marked call can succeed without
  reading. The caller must preserve any restrictions outside `e` in this case.
* `p < x.stop` iff `x.last = some r` for some `r`. This path is relative to `e`
  and describes the last read of **this** match, not the inherited mark. -/
def eval : Expr → Meaning s
  | .empty => fun _ _ => .fail
  -- Neither ε nor an anchor can contain a last read. A blocked entry is
  -- rejected by the caller, independently of whether the anchor would hold.
  | .epsilon => fun p _ => .done ⟨p, [], none⟩
  | .anchor a => fun p _ => if a.test p then .done ⟨p, [], none⟩ else .fail
  | .char c => atom (· == c)
  | .classes cs => atom (fun c => decide (c ∈ cs))
  -- The previous choice preceded the last read, so both arms are available.
  -- Only the arm containing that read inherits a mark. In V above, the R in
  -- the other arm is fresh. Prefix each new read on the way back out.
  | .alternate a b => fun p m => .fork
      ((eval a p (lhs m)).bind fun x => .done { x with last := x.last.map .left })
      ((eval b p (rhs m)).bind fun x => .done { x with last := x.last.map .right })
  -- Concatenation adds no choice of its own. Its entry is the left entry.
  -- If the previous last read was on the right, the left ran before it and
  -- is fresh now. Otherwise pass the left child its part of the mark.
  | .concat a b => fun p m =>
      (eval a p (lhs m)).bind fun x =>
        -- A previous last read on the left means the right then ran empty
        -- at p. If the left is empty now, the right entry is still blocked.
        -- In (a | ε) · $ after reading a and reaching EOF, a retry via ε stops here
        -- before testing $, even though the end-of-input test would pass.
        if x.stop = p ∧ (lhs m).isSome then .fail else
        -- An empty left preserves the original right mark, not x.last.
        -- A consuming left clears all earlier restrictions on the right.
        (eval b x.stop (if x.stop = p then rhs m else none)).bind fun y =>
          -- The right ran later, so its read wins if present. An empty right
          -- leaves the left read last. Keep both write sequences either way.
          .done ⟨y.stop, x.writes ++ y.writes, y.last.map .right <|> x.last.map .left⟩
  -- Opening the group preceded any previous read in its body, but closing
  -- it followed the last read. The body inherits the same path unchanged.
  | .group tag a => fun p m =>
      (eval a p m).bind fun x =>
        -- An empty retry would close this occurrence twice at p. For example,
        -- after group 1 (a | ε) reads a, its ε arm can succeed on a retry,
        -- but the close fails here. The problem is revisiting the close,
        -- not writing the same tag or value twice.
        if x.stop = p ∧ m.isSome then .fail else
        -- Surround the body's writes with the opening and closing positions.
        .done { x with writes := (2*tag,p) :: x.writes ++ [(2*tag+1,x.stop)] }
  | .loop req g a => fun p m =>
      -- A star with a `mustConsume` body shares its initial choice with the
      -- repeat-or-stop choice. With a mark, we already used it to stop at p.
      -- Reject re-entry before offering either the body or the zero-iteration exit.
      if !req && a.mustConsume && m.isSome then .fail else
      let take := (eval a p m).bind fun x =>
        -- This is the first body match of *this invocation*, possibly a retry.
        -- With a mark, the previous invocation used the post-iteration choice
        -- at p. An empty body would revisit it. A read makes it available again.
        if x.stop = p ∧ m.isSome then .fail else
        evalLoopTail g (eval a) x
      -- A plus requires `take`. A star that reached this point can also stop
      -- immediately, even on marked re-entry through a distinct initial choice.
      if req then take else choice g take (.done ⟨p, [], none⟩)

/-- Match `e` at exactly `p` with no inherited restrictions. Forget the last
read at each success, preserving all forks, failures, and duplicate results. -/
def tree (e : Expr) (p : s.Pos) : Tree (Result s) :=
  (eval e p none).bind fun x => .done (x.stop, x.writes)


end Regex.Data.Expr.Ordered