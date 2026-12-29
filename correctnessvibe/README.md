# Ordered PikeVM and bounded backtracker correctness

`NFA.compile` supplies the same instructions to the reference search and both production engines. The reference search explores branches in order and tracks visited nodes per path. The PikeVM shares a visited set across threads at each input position. The bounded backtracker shares one matrix across paths and successive start positions. Both preserve the first match and its capture slots.

`Backtracking/` defines the reference search and relates it to NFA paths. `PikeVM/` and `BoundedBacktracker/` verify the engines against that search. In the bounded proof, visited keys other than active ancestors cannot accept and have only visited successors. The path-local search would reject those ancestors anyway, so a shared-seen skip cannot remove a successful branch. After a failed start there are no active ancestors, and the driver reuses the covered set. `Search/` connects both proofs to `Regex.capture`.

## Verified results

| Theorem | Result |
| --- | --- |
| `Regex.VM.captureAnchoredWithEnd_eq_explore` | At a fixed start, the PikeVM and the reference search agree on failure, the match endpoint, and all capture slots. |
| `Regex.VM.captureNextWithEnd_eq_firstAtOrAfter` | The driver agrees with the reference search on failure or on the endpoint and capture slots of the first match at the earliest successful start. The reference search tries every valid start in order, including the end of the input. |
| `Regex.Backtracker.captureAnchoredSlots_eq_firstAt` | At an exact start, the bounded traversal agrees with the reference on failure, the endpoint, and all slots. |
| `Regex.Backtracker.captureNextWithEnd_eq_firstAtOrAfter` | Reusing the visited matrix across starts preserves the reference endpoint and slots. Erasing the endpoint yields production `captureNext`. |
| `Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter` | The production bounded backtracker returns the reference slots projected to any finite buffer size. |
| `Regex.IsSearchRegex.capture_eq_firstAtOrAfter` | `Regex.capture` returns the reference capture buffer for either engine, including unset slots. `findStart` skips only failed starts. Group zero records the winning start and endpoint. |

The driver theorems require `NFA.WellFormed`. The public theorem requires `Regex.IsSearchRegex` and covers the first match only. These proofs do not cover match iteration, equivalence to a lazy prefix, or Rust compatibility.

## Expr tree prototype

`ExprTree.lean` defines an executable anchored tree directly on `Expr`. Its
cursor contains a focused subexpression and its stack of surrounding frames.
The frames distinguish occurrences even when both alternatives are the same
expression. The cursor also identifies group closes and loop backedges. At
each input position a branch can visit a cursor once; a successful read clears
that branch's visited list. Successful leaves keep the ordered capture writes.

A required loop enters its body before considering the exit. An optional loop
with a `mustConsume` body starts at the same choice used on later iterations.
Other optional loops have a separate initial choice. In all three cases,
repetition reuses the same body occurrence.

This evaluator is an executable reference semantics, not a production
matcher. It builds the entire backtracking tree, which can grow exponentially,
and checking for a revisit compares the current cursor against its visited list.
The syntax inventory and the remaining UTF-8 bytes give a sufficient fuel
bound. Increasing fuel beyond it preserves even the unprojected writes.

`Expr.Ordered.tree_compile_eq` proves that replaying the capture writes on each
Expr leaf gives exactly the compiled NFA's anchored tree, including failing
branches. The proof relates continuation steps directly to NFA instructions
and does not use `NFA.Path`. The first result and the ordered leaves are
corollaries; `ExprTreeTest.lean` also compares both by execution.

The compiler proof assigns every instruction its cursor. The cursor table is
injective because different child frames distinguish different syntax
occurrences. On each fragment appended by `pushRegex`, decoding the real
instruction and its targets gives the same step as the cursor. The fragment
proof takes one assumption about the exit: its address labels the cursor
obtained by resuming out of the fragment. The `step_at` lemma exposes the
instruction and the lookup for each successor. Tree equality, endpoint
completeness, and fuel adequacy all use it. A loop's body range excludes its
patched backedge.

`Expr.Ordered.firstAtOrAfter_compile_eq` extends this result to unanchored
search. Both sides try valid starts in input order, including EOF, and agree
on the earliest start, endpoint, and every capture slot.

`Expr.Ordered.captures_of_mem_leaves` gives an `Expr.Captures` derivation for
each successful leaf, with the same ordered capture writes.
`Expr.Ordered.materialized_captures_of_mem_leaves` gives the corresponding
group pairs when nested groups have disjoint tags.
`Expr.Ordered.exists_leaf_iff_captures` proves equivalence of reachable
endpoints after forgetting captures. Its reverse direction uses a shortest
execution to show that revisit checks do not remove any reachable endpoint.
`Regex.IsSearchRegex.tree_firstAtOrAfter_eq_of_findStart` uses capture soundness
to show that the prefilter preserves the complete unanchored tree result
without using `NFA.Path`.

## Build and test

```sh
cd correctnessvibe
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```
