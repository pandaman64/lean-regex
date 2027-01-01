# Ordered PikeVM and bounded backtracker correctness

`NFA.compile` supplies the same instructions to the reference search and both production engines. The reference search explores branches in order and tracks visited nodes per path. The PikeVM shares a visited set across threads at each input position. The bounded backtracker shares one matrix across paths and successive start positions. Both preserve the first match and its capture slots.

Under `RegexCorrectness/Ordered/`, `Backtracking/` defines the reference search over production NFA nodes. `PikeVM/` and `BoundedBacktracker/` verify the engines against that search. In the bounded proof, visited keys other than active ancestors cannot accept and have only visited successors. The path-local search would reject those ancestors anyway, so a shared-seen skip cannot remove a successful branch. After a failed start there are no active ancestors, and the driver reuses the covered set. `Search/` connects both proofs to the public search APIs.

## Verified results

| Theorem | Result |
| --- | --- |
| `Regex.VM.captureAnchoredWithEnd_eq_explore` | At a fixed start, the PikeVM and the reference search agree on failure, the match endpoint, and all capture slots. |
| `Regex.VM.captureNextWithEnd_eq_firstAtOrAfter` | The driver agrees with the reference search on failure or on the endpoint and capture slots of the first match at the earliest successful start. The reference search tries every valid start in order, including the end of the input. |
| `Regex.Backtracker.captureAnchoredSlots_eq_firstAt` | At an exact start, the bounded traversal agrees with the reference on failure, the endpoint, and all slots. |
| `Regex.Backtracker.captureNextWithEnd_eq_firstAtOrAfter` | Reusing the visited matrix across starts preserves the reference endpoint and slots. Erasing the endpoint yields production `captureNext`. |
| `Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter` | The production bounded backtracker returns the reference slots projected to any finite buffer size. |
| `Regex.IsSearchRegex.capture_eq_firstAtOrAfter` | `Regex.capture` returns the reference capture buffer for either engine, including unset slots. `findStart` skips only failed starts. Group zero records the winning start and endpoint. |

The driver theorems require `NFA.WellFormed`; the public search theorems require
`Regex.IsSearchRegex`. `Regex.backtracker_eq_vm` compares the complete buffer results of both
engines for every well-formed NFA and buffer length. `Regex.IsSearchRegex.captureNextBuf_eq_ordered`
relates public search to the Expr specification. `findAll_eq_ordered` and `captureAll_eq_ordered`
compare entire arrays against the ordered iterator specification, including their order.

The existing soundness and completeness theorems follow from these equalities. The old NFA
path and capture-history proofs have been removed. Endpoint completeness asserts that a
successful leaf exists for each reachable endpoint, without requiring every capture history
at that endpoint to occur in the ordered tree.
The experimental `Regex.IsSearchRegex.Ordered` buffer soundness, completeness, and
`searchNext_some` theorems now use their original names under `Regex.IsSearchRegex`.

## Ordered expression semantics

`ExprTree/Basic.lean` defines the ordered tree directly on `Expr`. Alternation forks, concatenation substitutes the right tree at every successful left leaf, and groups wrap the body's ordered capture writes. A loop may finish its first iteration without consuming input. To try another iteration, it passes the syntactic location of the previous iteration's last read to its body. A successful later iteration must advance the input. The evaluator needs no program counter, stack of frames, visited set, or fuel.

The compiler proof works on actual `pushRegex` fragments, not on a second machine. An empty success blocks the fragment's entry and preserves visited nodes outside the fragment. A consuming success clears the outside history and establishes a local invariant indexed by the last read. `Compiler/Fragment`, `Compiler/Primitive`, and `Compiler/Compose` use these conditions to prove correctness for an arbitrary continuation. `Compiler/Correctness` applies those lemmas to the regions allocated by the compiler.

`Expr.Ordered.tree_compile_eq` preserves the entire anchored tree after replaying writes into slots, including failed branches and duplicate successes. `captures_of_mem_leaves` establishes exact write soundness against `Expr.Captures`; the converse `exists_leaf_iff_captures` forgets the writes and compares endpoints. Endpoint completeness is proved by induction on `Expr`, independently of compilation. A shortest sequence of loop iterations has no removable empty iteration and no adjacent pair that can be fused. The fusion-or-replay lemma then shows that the evaluator can take each remaining iteration with the previous iteration's mark. `firstAtOrAfter_compile_eq` extends equality to unanchored search including EOF, and `tree_firstAtOrAfter_eq_of_findStart` justifies prefilter skipping.

## Build and test

```sh
cd correctness
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```
