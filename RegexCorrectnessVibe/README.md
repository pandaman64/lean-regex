# Linden-style anchored semantics spike

Sources: [Linden, §§3 and 6](https://arxiv.org/html/2507.13091v3). These are independent Lean definitions for the existing `Regex.Data.Expr`, not a line-by-line port of the Rocq development. Nothing here is imported by the shipped engine or replaces its specifications.

```sh
cd RegexCorrectnessVibe
lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic
lake build --wfail
```

- `RegexCorrectnessVibe/Linden.lean`: ordered finite tree, continuation on every successful prefix, first successful leaf, optional-iteration progress, and capture traces. Each successful iteration consumes at least one UTF-8 byte, so the number of remaining bytes bounds the number of iterations. `observe` reports an anchored result with byte offsets. `reset = true` applies ECMAScript-style iteration resets on this fragment; `false` preserves earlier captures but does **not** restore Rust's behavior on nullable repetitions.
- `LindenCorrespondence.lean`: every leaf projects to `Captures`. Conversely, **all endpoints** agree unconditionally; removing zero-width iterations preserves endpoints because no `Expr` construct reads captures. For exact capture histories, `projects_iff_captures` assumes `ProgressSafe` (each successful body of each star consumes input, on the given haystack). `exists_leaf_iff_searchProblem` gives the unanchored existential corollary, not a priority theorem. `keep_iff_old_mem` compares group-map membership against a *given* valid old `BacktrackingTree` under `Disjoint` and `ProgressSafe`; it does not compare order or prove the old tree exists.
- `LindenTest.lean`: priority, continuation retry, greedy/lazy, UTF-8 progress, reset vs keep, and a checked counterexample to unconditional equality of capture histories. It also runs the existing capture API: `((a)|b)*` on `ab` retains group 2 `a`; `()*` on the empty string has a participating empty group 1, whereas the port skips that iteration regardless of reset policy.

## Anchored Lean PikeVM follow-up

- `Ordered.lean` lowers `Expr` to ordered control points without calling the production compiler. A star has distinct entry and loop points sharing one body. The ordered DFS rejects a repeated control at the same input position **on that path** and resets its visited list after consuming a character. Captures are last-write-wins. The search budget is bounded by the remaining UTF-8 bytes and the number of controls; `Ordered.explore_stable` proves that more fuel cannot change the tree once that bound is reached. It limits individual paths, not total work: constructing the search tree can still take exponential time and space.
- `OrderedCompile.lean` proves `graph_eq_compile`: the controls, addresses, entry, and ordered alternatives agree with `NFA.compile` for every `Expr`, under a per-instruction renaming. This is a compiler theorem, not a search theorem.
- `AnchoredVM.lean` reuses the production PikeVM's closure and character step but starts only at the supplied position. The direct driver, `captureAnchoredWithEnd`, records the winning endpoint itself. Only the older adapters use a fresh synthetic group to recover the endpoint, without exposing its slots. No production code or surface `+` lowering changes.
- The initial local rule (`observeLocal`) accepts an empty first iteration but disallows subsequent empty iterations. It disagrees with the VM on `(((b|(a*?)))+)*` and `ba`: both end at byte 2, but the VM writes `(2, 2)` to the inner captures where the local model leaves `(1, 2)`. This regression is retained alongside the differential tests for ordered control search.
- `captureAnchoredWithEnd_eq_explore` proves that ordered DFS and the anchored PikeVM under `HistoryStrategy` agree on failure or the first match's endpoint and every capture slot, for every well-formed NFA at any supplied start. The proof justifies cross-thread deduplication. It does not cover unanchored search, match iteration, or Rust compatibility.

## Unanchored production PikeVM

`UnanchoredSpec.lean` defines `Ordered.firstAtOrAfter`: try the same ordered DFS from each valid position of the original string, including EOF, and return the first successful start, endpoint, and slots. `firstAtOrAfter_some_iff` gives start minimality and the winning anchored result; `firstAtOrAfter_none_iff` characterizes failure.

`UnanchoredVM.lean` adds a proof-only endpoint-tracking driver. `Regex.VM.captureNextWithEnd_erase` proves that forgetting its endpoint gives the unchanged production `captureNext` under any strategy. No extra capture slot is reserved. `PikeBridge/UnanchoredDriver.lean` proves `captureNextWithEnd_eq_firstAtOrAfter` for every well-formed NFA under `HistoryStrategy`; `captureNext_eq_firstAtOrAfter_slots` states the resulting equality directly for production `captureNext`. For arbitrary NFAs the starting position is a specification witness, not a field recovered from a capture slot.

`PikeBridge/PublicCapture.lean` extends the result to `Regex.capture` for `IsSearchRegex` values using the PikeVM (`useBacktracker = false`). `capture_eq_firstAtOrAfter` equates the entire public buffer with the slots of the winning ordered path. `get_zero_of_firstAtOrAfter` identifies group zero with the chosen start and endpoint, including an empty match. The bridge reuses production `BufferStrategy` refinement (`Buffer.lean`), reconstructs the accepted path and its writes (`OrderedPath.lean`), and proves `findStart` skips only failed starts (`SkipStarts.lean`). This does not prove match iteration, lazy-prefix equivalence, or Rust compatibility.

The driver proof orders the current frontier, the saved accept, and as-yet-untried starts in that order. When a character step leaves no candidate, the next start is appended to the existing epsilon frontier using `ClosureBatch.preserves_resume`; it is not evaluated with a separate seen set. Once a candidate exists, new starts can be omitted, but higher-priority continuations still run. The regression cases cover both outcomes of an earlier continuation competing with a later accept, saved empty matches, UTF-8 positions, EOF, and failure. The driver theorem alone does not cover the public `Regex` wrapper or match iteration and has no lazy-prefix compilation premise.

## Opt-in compiler with shared mandatory repeats

`Fixed.parse` keeps quantifiers until the experimental `Fixed.compile` stage. `e+` enters a shared body directly; its continuation is the ordered loop branch, not a separate compilation of `e*`. For `{n,}` with `n ≥ 1`, only the last mandatory copy is reused by the loop; bounded-repeat lowering is unchanged. An explicit `e · e*` still has two bodies. `parseAst` is exposed to reuse the existing frontend; the shipped `Regex.parse`/`re!` still select the old compiler.

`Fixed.compile_wf` proves that the emitted NFA is well formed. `Fixed.graph_eq_compile` proves that the independent ordered model and this compiler agree on the entry, instructions, and priority order, for every corrected intermediate term. Together they specialize the generic anchored `HistoryStrategy` theorem to `Fixed.searchTree.first` via `fixed_captureAnchoredWithEnd_eq_first`. On `(((b|(a*?)))+)*` and `ba`, the fixed model and VM return group 1 `ba` and groups 2–4 `a`, matching the pinned `regex` and `regex-lite` probes. The differential suite checks both lowerings separately; the Rust probes are regression evidence, not a compatibility theorem.

## Exact trees for star and optional plus

`RepeatTreeEq.lean` proves `star_tree_eq_optional_plus` for every `Fixed.Term` and start position, with matching greedy or lazy preferences on both sides. This is equality of the complete `searchTree` (not equality of only the first match or deduplicated leaves). The proof removes the entry wrappers and uses `Ordered.explore_stable` to compare the remaining fuel budgets. Greedy shares a closed prefix without readdressing controls. Lazy allocates the epsilon arm first, preserving address 0 and shifting every other control by one. The relocation proof maps target addresses and visited controls, but leaves capture slots unchanged. Whole-tree tests also cover suffix continuations, nested repetition, and UTF-8; equality in arbitrary contexts is not yet proved.

## PikeVM proof bridge

The proof is split into layers; `PikeBridge.lean` remains the entry point:

| Module | Responsibility | Main result |
| --- | --- | --- |
| `PikeBridge/Closure.lean` | Ordered worklists and path-local DFS, independent of VM search state | `ClosureBatch.preserves_first`, `ClosureBatch.preserves_resume` |
| `PikeBridge/Projection.lean` | Project production sparse sets, capture histories, epsilon closure, and one consuming step | `epsilonClosure_projectsFrame`, `stepChar_preserves_resume` |
| `PikeBridge/Driver.lean` | Verify priority through the whole character scan and anchored driver | `captureAnchoredWithEnd_eq_explore` |
| `PikeBridge.lean` | Transfer the generic NFA theorem to `Fixed.Term` and project to the public observation | `fixed_captureAnchoredWithEnd_eq_first`, `observeVMWithEnd_eq_observe` |

`PikeBridge/Projection.lean` projects the production epsilon push and epsilon closure under `HistoryStrategy` to ordered worklist semantics. `epsilonClosure_projectsFrame` preserves seen-state membership, the first accepting payload, and the exact order and capture slots of the retained frontier (`char`, character class, and accept). `ClosureFrameRun.deterministic` makes all three outputs unique. `stepChar_projectsFrame` proves that a single thread either leaves the next frontier untouched or seeds its epsilon closure at the next position with that thread’s captures. These projections need only `NFA.WellFormed`, not a hypothesis that the graph came from `Fixed.compile`.

`FrontierCoverage` relates the shared seen set to path-local DFS ancestors and the accumulated frontier. `ClosureBatch.preserves_first` uses this invariant, distinct in-bounds ancestors, and sufficient fuel to prove that pruning preserves the entire first result for continuations whose success is independent of prior captures. The proof does not equate the standalone suffixes of threads with the same PC but different visited histories. `epsilonFirst_resume_eq_explore` splits DFS at the first accepting or consuming control, and `stepChar_preserves_resume` applies the result to a production character step into an existing frontier.

`eachStepChar_go_preserves_resume` lifts the result to a whole frontier scan and handles both early stops: reaching the current accept sentinel and finding a candidate at the next position. `captureAnchoredWithEnd_eq_explore` proves exact agreement (failure, endpoint and all slots) for **every well-formed NFA** and every supplied start. The endpoint-tracking driver executes the production closure and character steps; `captureAnchoredWithEnd_erase` recovers `captureAnchored` upon forgetting the endpoint. `Fixed.graph_eq_compile` is the separate compiler theorem used to transfer the generic result to `Fixed.searchTree.first` in `fixed_captureAnchoredWithEnd_eq_first`.

`Fixed.observeVMWithEnd_eq_observe` proves observable agreement for the endpoint-tracking adapter and every list of capture tags. The older `Fixed.observeVM` adapter, which compiles a synthetic outer group to recover the endpoint, is still only compared by regression tests. The anchored theorem does not cover unanchored search or match iteration.

## Original Linden verdict: PARTIAL

The port and bridge are viable: the sets of possible match ranges agree with `Expr.Captures` and the projected capture histories agree on the progress-safe fragment. Do not use this tree unchanged as a Rust oracle. Specify Rust's nullable-loop behavior separately before attempting a theorem that the existing PikeVM returns the first successful leaf. The priority theorem above is for the corrected `Fixed` tree, not for the original Linden-style tree. No proof of equivalence to Warblre is claimed. This prototype is a semantic reference and can build exponentially large trees; it is not a replacement engine.
