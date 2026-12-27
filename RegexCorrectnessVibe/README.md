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

## Verdict: PARTIAL

The port and bridge are viable: the sets of possible match ranges agree with `Expr.Captures` and the projected capture histories agree on the progress-safe fragment. Do not use this tree unchanged as a Rust oracle. Specify Rust's nullable-loop behavior separately before attempting a theorem that the existing PikeVM returns the first successful leaf. No proof of priority equality with PikeVM or equivalence to Warblre is claimed. This prototype is a semantic reference and can build exponentially large trees; it is not a replacement engine.
