# Ordered PikeVM correctness

`NFA.compile` supplies the same instructions to the reference search and the PikeVM. The reference search explores branches in order and tracks visited nodes per path. The PikeVM shares a visited set across threads at each input position. Sharing that set preserves the first match and its capture slots.

The modules are grouped by dependency. `Backtracking/` defines the reference search and relates it to NFA paths. `PikeVM/` verifies the VM against that search. `Search/` connects the result to `Regex.capture`.

## Verified results

| Theorem | Result |
| --- | --- |
| `Regex.VM.captureAnchoredWithEnd_eq_explore` | At a fixed start, the PikeVM and the reference search agree on failure, the match endpoint, and all capture slots. |
| `Regex.VM.captureNextWithEnd_eq_firstAtOrAfter` | The driver agrees with the reference search on failure or on the endpoint and capture slots of the first match at the earliest successful start. The reference search tries every valid start in order, including the end of the input. |
| `Regex.IsSearchRegex.capture_eq_firstAtOrAfter` | When `useBacktracker = false`, `Regex.capture` returns the reference capture buffer, including unset slots. `findStart` skips only failed starts. Group zero records the winning start and endpoint. |

The driver theorems require `NFA.WellFormed`. The public theorem requires `Regex.IsSearchRegex` and covers the first match only. These proofs do not cover match iteration, equivalence to a lazy prefix, or Rust compatibility.

## Build and test

```sh
cd correctnessvibe
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```
