# Working on lean-regex

## Build and test

Install [Elan](https://github.com/leanprover/elan) and make sure `lake` is on your `PATH`.
Each package has its own `lean-toolchain` file. Run the blocks below from the
repository root. The subshells keep each Lake command in the right package.
CI uses `--wfail` to treat build warnings as errors.

### Regex library

```sh
(cd regex &&
  lake build --wfail &&
  lake test &&
  lake exe CorpusTest --verify &&
  lake exe CorpusTest --verify --backtracker)
```

`lake test` checks the Lean test modules. Run `CorpusTest` separately to verify
the corpus against both engines: the VM first, then the backtracker.

### Correctness proofs

Rebuild the proofs after changing `regex/` or `correctness/`. The proof package
uses the local library in `../regex`. Fetch the Mathlib cache on a fresh
checkout to avoid compiling dependencies from source.

```sh
(cd correctness &&
  lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic &&
  lake build --wfail)
```

### Experimental packages

For changes to the ordered matching proofs, fetch the Mathlib cache before
building. The default build includes `PikeTest` and `ExprTreeTest`.

```sh
(cd correctnessvibe &&
  lake exe cache get Mathlib.Data.DFinsupp.Defs Mathlib.Tactic &&
  lake build --wfail)
```

For the flat PikeVM, run the benchmark driver's correctness check:

```sh
(cd regexvibe && lake build --wfail && lake exe Bench --check)
```

## Naming

Follow the [Lean standard library naming conventions](https://github.com/leanprover/lean4/blob/master/doc/std/naming.md).
Use `UpperCamelCase` for types, `lowerCamelCase` for functions and data, and
`snake_case` for theorems. Put related declarations in the type's namespace.
