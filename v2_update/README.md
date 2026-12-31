# Rational and pure-dyadic `<4,4,4>:48` stability, factored SLPs, and `<5,5,5>:93` integer SLP

Zining Li, Independent Researcher. Verification supplement, version 2.0.0.

## Replay

Use Linux x86-64 (or any 64-bit platform) with Python 3.10 or later (standard
library only) and the official Lean 4.36.0 distribution including `leanchecker`.
The file `lean-toolchain` pins `leanprover/lean4:v4.36.0`. No downloads, GPU,
search, or external Python packages are required. From this directory:

```sh
BIN=$(dirname "$(elan which lean)")
env -i PATH="$BIN:/usr/bin:/bin" python3 -I -B verify_all.py
```

The script compiles and checks all certificates inside a fresh temporary
directory, prints JSON status lines, and exits 0 only after the final line
reports `"test": "complete", "all_passed": true`.

## Contents and scope

- `certificates/`: exact rational and pure-dyadic `<4,4,4>:48` decompositions
  (`base_fam1_gamma120.json`, `gamma_Q.json`, `efficient_Q.json`,
  `compact_Q.json`, `small_Q.json`, `dyadic_compact.json`,
  `dyadic_compact_basis.json`, `dyadic_low.json`, `dyadic_low_basis.json`),
  two factored `d=(16,16,16)` SLPs (`factored_202_174.json`,
  `factored_203_173.json`), and one `<5,5,5>:93` integer SLP
  (`slp_5x5_315.json`).
- `lean/`: seven Lean 4.36.0 modules (`Algebraic.lean`, `Sharp.lean`,
  `Q202.lean`, `Q203.lean`, `Witness5x5.lean`, `Compact.lean`, `Dyadic.lean`,
  108 theorem declarations total). Six modules import only `Init`;
  `Sharp.lean` imports `Algebraic`. Every module is compiled with
  `lean -j1 --trust=0` and replayed with `leanchecker --fresh -v`.
  All `#print axioms` checks permit only `propext`, `Classical.choice`, and
  `Quot.sound`; `Compact.bound`, `Dyadic.bound`, `Algebraic.interval`, and
  `Algebraic.upper` have empty axiom dependencies.
- `verify_all.py`: checks exact Brent equations by both cleared-denominator
  matrix-unit evaluation and sparse rational tensor accumulation, verifies
  basis-transformation identities and invertibility for both pure-dyadic
  witnesses, verifies SSA legality, stage counts, and determinants for all
  three SLPs, executes 11 destructive negative controls (9 Python and 2 Lean),
  and runs the Lean kernel replays.

Lean checks the cleared-denominator algebraic identities, interval bounds,
and pure-dyadic output growth bounds. The grouping reduction to the four-row
matrix, real-root uniqueness, floating-point rounding error behavior, and
global rank/addition optimality lie outside the Lean proofs.

Code: MIT (`LICENSE`). Documentation and certificates: CC BY 4.0.
