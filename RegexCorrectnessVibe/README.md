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
- `AnchoredVM.lean` reuses the production PikeVM's closure and character step but starts only at the supplied position. A fresh synthetic group records the endpoint; its slots are not exposed. No production code or surface `+` lowering changes.
- The initial local rule (`observeLocal`) accepts an empty first iteration but disallows subsequent empty iterations. It disagrees with the VM on `(((b|(a*?)))+)*` and `ba`: both end at byte 2, but the VM writes `(2, 2)` to the inner captures where the local model leaves `(1, 2)`. This regression is retained alongside the differential tests for ordered control search.
- Still open: prove ordered DFS and the anchored PikeVM produce the same first match and captures for all inputs, in particular the justification for cross-thread deduplication. No theorem about unanchored search or Rust compatibility is claimed.

## Opt-in compiler with shared mandatory repeats

`Fixed.parse` keeps quantifiers until the experimental `Fixed.compile` stage. `e+` enters a shared body directly; its continuation is the ordered loop branch, not a separate compilation of `e*`. For `{n,}` with `n ≥ 1`, only the last mandatory copy is reused by the loop; bounded-repeat lowering is unchanged. An explicit `e · e*` still has two bodies. `parseAst` is exposed to reuse the existing frontend; the shipped `Regex.parse`/`re!` still select the old compiler.

`Fixed.compile_wf` proves that the emitted NFA is well formed. `Fixed.graph_eq_compile` proves that the independent ordered model and this compiler agree on the entry, instructions, and priority order, for every corrected intermediate term. The same anchored VM harness runs the fixed NFA. On `(((b|(a*?)))+)*` and `ba`, the fixed model and VM return group 1 `ba` and groups 2–4 `a`, matching the pinned `regex` and `regex-lite` probes. The differential suite checks both lowerings separately; these tests are not the still-open ordered DFS versus PikeVM theorem.

## Exact trees for star and optional plus

`RepeatTreeEq.lean` proves `star_tree_eq_optional_plus` for every `Fixed.Term` and start position, with matching greedy or lazy preferences on both sides. This is equality of the complete `searchTree` (not equality of only the first match or deduplicated leaves). The proof removes the entry wrappers and uses `Ordered.explore_stable` to compare the remaining fuel budgets. Greedy shares a closed prefix without readdressing controls. Lazy allocates the epsilon arm first, preserving address 0 and shifting every other control by one. The relocation proof maps target addresses and visited controls, but leaves capture slots unchanged. Whole-tree tests also cover suffix continuations, nested repetition, and UTF-8; equality in arbitrary contexts is not yet proved.

## PikeVM proof bridge

`PikeBridge.lean` projects the production epsilon push and epsilon closure under `HistoryStrategy` to an ordered worklist relation on seen-state membership and the first accepting capture payload. The projection does not include the consuming frontier or per-state update buffer. The projected relation is deterministic. At end of input, `fixed_captureAnchored_end_eq_first_of_noChoice` identifies the real anchored driver with `Fixed.searchTree.first` on compiled graphs without a split instruction, including failure and every capture slot.

`firstThread_drop_later` proves that deleting a later thread with the same address preserves the whole first result **when the position and path-local visited history are shared**. Capture values do not affect success, but visited controls can: the tests formalize a two-node example in which changing only the visited set flips success. This is not a counterexample to PikeVM: extending the theorem to split graphs and consuming frontiers still needs an invariant relating pending work and higher-priority visits, including the order of the character frontier.

## Original Linden verdict: PARTIAL

The port and bridge are viable: the sets of possible match ranges agree with `Expr.Captures` and the projected capture histories agree on the progress-safe fragment. Do not use this tree unchanged as a Rust oracle. Specify Rust's nullable-loop behavior separately before attempting a theorem that the existing PikeVM returns the first successful leaf. No general proof of priority equality with PikeVM or proof of equivalence to Warblre is claimed. This prototype is a semantic reference and can build exponentially large trees; it is not a replacement engine.
