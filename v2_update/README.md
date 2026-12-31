# Fast Matrix Multiplication Bilinear Schemes & SLPs (v2.0: 4x4:48 Dyadic gamma=117.75, 5x5:93 315-Step Integer SLP, Lean 4.36.0)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/HushanTech/fmm-4x4-48-stability-slp>  
**Release:** `v2.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Version 2.0.0 upgrade adding audited `r10_codex`–`r12_codex` exact algebraic witnesses:
- **4x4:48 pure-dyadic growth factor `gamma ~ 117.74951897` (< 120)** (`r12_codex`, plus compact denominator-2048 witness `gamma = 1004284279/8388608 ~ 119.7200` and pure-Init Lean 4.36.0 proof).
- **4x4:48 decomposed 202-step SLP** (`r10_codex`, noting recursive constant prefers the 204-step `v1` baseline due to residual +6 steps).
- **5x5:93 integer SLP compressed to 315 additions/subtractions** (`r11_codex`: 81 left + 85 right + 149 output, exact coefficients in `{0, +/-1}`, no shifts/extra negations/dead instructions).

## Honest Scope & Open Boundaries

Reports exact algebraic growth factor gamma and integer op counts; floating-point wall-clock speed and rounding error benchmarks are not claimed for the large-denominator (2^104) dyadic witness.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `96` (558,161 bytes uncompressed; `6` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=39 err=0, json_checked=12 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
