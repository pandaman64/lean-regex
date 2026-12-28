# Ordered PikeVM and bounded backtracker correctness

`NFA.compile` supplies the same instructions to the reference search and both production engines. The reference search explores branches in order and tracks visited nodes per path. The PikeVM shares a visited set across threads at each input position. The bounded backtracker shares one matrix across paths and successive start positions. Both preserve the first match and its capture slots.

`Backtracking/` defines the reference search and relates it to NFA paths. `PikeVM/` and `BoundedBacktracker/` verify the engines against that search. In the bounded proof, visited keys other than active ancestors cannot accept and have only visited successors. The path-local search would reject those ancestors anyway, so a shared-seen skip cannot remove a successful branch. After a failed start there are no active ancestors, and the driver reuses the covered set. `Search/` connects both proofs to `Regex.capture`.

## Verified results

| Theorem | Result |
| --- | --- |
| `Regex.VM.captureAnchoredWithEnd_eq_explore` | At a fixed start, the PikeVM and the reference search agree on failure, the match endpoint, and all capture slots. |
| `Regex.VM.captureNextWithEnd_eq_firstAtOrAfter` | The driver agrees with the reference search on failure or on the endpoint and capture slots of the first match at the earliest successful start. The reference search tries every valid start in order, including the end of the input. |
| `Regex.NFA.Semantics.BoundedBacktracker.captureAnchoredSlots_eq_firstAt` | At an exact start, the bounded traversal agrees with the reference on failure, the endpoint, and all slots. |
| `Regex.NFA.Semantics.BoundedBacktracker.captureNextEndpoint_eq_firstAtOrAfter` | Reusing the visited matrix across starts preserves the reference endpoint and slots. Erasing the endpoint yields production `captureNext`. |
| `Regex.Backtracker.captureNextBuf_eq_firstAtOrAfter` | The production bounded backtracker returns the reference slots projected to any finite buffer size. |
| `Regex.IsSearchRegex.capture_eq_firstAtOrAfter` | `Regex.capture` returns the reference capture buffer for either engine, including unset slots. `findStart` skips only failed starts. Group zero records the winning start and endpoint. |

The driver theorems require `NFA.WellFormed`. The public theorem requires `Regex.IsSearchRegex` and covers the first match only. These proofs do not cover match iteration, equivalence to a lazy prefix, or Rust compatibility.

## Build and test

```sh
cd correctnessvibe
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```
