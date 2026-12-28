# Ordered PikeVM correctness

This experimental package verifies match priority and captures without changing the shipped engine. The reference depth-first search and the PikeVM both use the production Thompson NFA. The compiler is not reimplemented here.

```sh
cd RegexCorrectnessVibe
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```

## Reference search

`Ordered.explore` visits `NFA.Node` instructions in branch order. Each path rejects revisiting a node at the same input position and resets its visited list after consuming a character. Sibling paths do not share that list. Captures use last-write-wins and distinguish an unset slot from a participating empty range. `Ordered.explore_stable` proves that extra fuel does not change the tree beyond the bound from the remaining UTF-8 bytes and the number of nodes. The tree is a specification, not an efficient engine.

`Ordered.anchoredFirst` takes the first successful leaf at a supplied start. `Ordered.firstAtOrAfter` tries legal positions in the original string, including EOF. `firstAtOrAfter_some_iff` identifies the least successful start and its winning endpoint and captures; `firstAtOrAfter_none_iff` characterizes failure.

## Verified drivers

| Result | Guarantee |
| --- | --- |
| `captureAnchoredWithEnd_eq_explore` | The fixed-start PikeVM over any well-formed NFA agrees with ordered DFS on failure, endpoint, and all slots. The endpoint adapter erases to `captureAnchored`. |
| `captureNextWithEnd_eq_firstAtOrAfter` | The unanchored PikeVM over any well-formed NFA chooses the same endpoint and slots as the reference search. The endpoint adapter erases to the unchanged `Regex.VM.captureNext`. An arbitrary NFA need not store its winning start in a slot. |
| `Regex.IsSearchRegex.capture_eq_firstAtOrAfter` | Public `Regex.capture`, when using the PikeVM, returns the corresponding entire bounded buffer. `findStart` skips only failed starts, and group zero records the chosen start and endpoint, including empty matches. |

The closure proof tracks unfinished DFS ancestors separately from finished nodes and the ordered frontier. This is what justifies sharing a visited set across VM threads: it does not assume paths with the same PC but different histories have identical standalone suffixes. The unanchored driver keeps higher-priority continuations ahead of a saved accept and appends new starts only when no candidate is known. The API proof reconstructs accepting NFA paths, reuses the production buffer refinement, and proves the filter cannot skip a winning start.

The tests use the production compiler for nullable and consuming repetitions, bounded counts, greedy and lazy priority, missing versus empty captures, UTF-8 and left-context assertions, and competing starts. Match iteration, lazy-prefix equivalence, and Rust compatibility are outside the proof scope.
