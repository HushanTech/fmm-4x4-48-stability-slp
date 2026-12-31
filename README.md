# Fast Matrix Multiplication Stability ($\gamma_{\max} < 128$), Factored SLPs, and Lean 4 Obstructions

**Author:** Ziping Li (Hushan Tech, ares@hushantech.com)  
**Repository:** <https://github.com/HushanTech/fmm-4x4-48-stability-slp>

This repository provides independently cold-verified rational/integer bilinear matrix multiplication schemes, exact instruction-level straight-line programs (SLPs), and standalone Lean `v4.36.0` formal obstruction proofs (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Verified Highlights

### 1. Breaking the $\gamma_{\max} = 128$ Stability Barrier for $\langle 4,4,4 \rangle : 48$ ($\mathbb{Q}$)
Escaping the De Groote $\mathrm{GL}_4(\mathbb{R})^3$ orbit of `jgdumas/plinopt`'s `accurate-Ginfinf128` (`gamma_max = 128`, `amp_sum = 2048`, `Ginf2 = 24.0`, `nnz = 976`):

| Witness | $\gamma_{\max}$ | $\mathrm{amp}_{\mathrm{sum}}$ | $G_{\infty,2}$ | $\mathrm{nnz}$ | $\mathrm{lcm\_den}$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `upstream_ref_4x4x4_r48_accurate_Ginfinf128_Q.json` | $128.000000$ | $2048.00$ | $24.000$ | $976$ | $2$ |
| `4x4x4_r48_gamma_119p755_min_Q.json` | **$119.754949$** (`25089021/209503`) | $1491.83$ | $58.181$ | $928$ | $419006$ |
| `4x4x4_r48_gamma_119p78_lcm12_Q.json` | $119.777778$ (`1078/9`) | $1480.89$ | $56.778$ | $928$ | $12$ |
| `4x4x4_r48_gamma_120_dyadic_lcm4_Q.json` | **$120.000000$** (exact integer) | $1920.00$ | $27.000$ | $1000$ | **$4$** |
| `4x4x4_r48_gamma_123p34_all5_Q.json` | $123.341436$ (`111624/905`) | $1948.36$ | **$23.884$** | **$864$** | $5430$ |
| `4x4x4_r48_amp_1400_dyadic_lcm8_Q.json` | $125.000000$ | **$1400.00$** | $41.250$ | $928$ | $8$ |

### 2. Exact Factored & Standard SLPs (`0` hidden ops, `0` both-neg / output-neg ops)
- **`4x4x4_r48_Q_d16_factored_204_slp.json`**: $d=(16,16,16)$ factored $\mathbb{Q}[1/2]$ scheme with **`36` conversion + `168` residual = `204` total ops** (`det(Phi_A) = -1/4`, `det(Phi_B) = 1/4`, `det(Phi_C) = -1`), beating `PLinOpt 4x4x4_48_203-16` (`212` ops).
- **`4x4x4_r48_Q_d24_24_32_factored_215_slp.json`**: $d=(24,24,32)$ factored $\mathbb{Q}[1/2]$ scheme with **`119` conversion + `96` residual = `215` total ops**, beating `PLinOpt 4x4x4_48_203-24-24-32` (`237` ops).
- **`5x5x5_r93_Z_342_slp.json`** + **`5x5x5_r93_nnz968_Z.json`**: Pure-$\mathbb{Z}$ $\langle 5,5,5 \rangle : 93$ ($\mathrm{nnz} = 968$, entries in $\{-1,0,1\}$) compiled into **`342` exact integer additions** (`0` shifts).
- **`4x4x4_r48_accurate_Ginfinf128_284_slp.json`** (`284` ops preserving `gamma_max=128, nnz=976`) and **`4x4x4_r48_sparse_nnz616_210_slp.json`** (`210` ops preserving `nnz=616`).

### 3. Lean 4.36.0 Formal Obstructions (`lean/`)
- `HenselObstruction4x4x4.lean`: AlphaTensor-47 ($\mathbb{F}_2$) exact mod-$2$ Brent equations & no $\mathbb{Z}/4\mathbb{Z}$ or $\mathbb{Z}$ lift.
- `DyadicObstruction4x4x4.lean`: Dyadic $k_r$ invariants and Tucker projection lemma giving $\mathrm{rank}_{\mathbb{F}_2,\mathbb{Z}}(T_{\mathrm{res},16}) \ge 12$.
- `SubspaceObstruction4x4x4.lean`: $1{,}351$-node $B_4$ orbital Farkas certificate tree proving `T8_rank_F2_ge_16` and `Tres16_rank_F2_and_Z_ge_16` ($\mathrm{rank}_{\mathbb{F}_2}(T_8) \ge 16$, $\mathrm{rank}_{\mathbb{Z}}(T_{\mathrm{res},16}) \ge 16$), plus pairwise irreducibility of all $1{,}081$ pairs of AlphaTensor-47.
- **Explicit Scope**: Lean~4 proves local/conditional obstructions on the fixed De Groote residual tensor $T_{\mathrm{res},16}$ (via $T_8$) and AlphaTensor-47, not global rank lower bounds for general $\langle 4,4,4 \rangle$ schemes.

## Verification

```bash
python3 -B verify_all.py
bash lean/verify_lean.sh   # Requires Lean v4.36.0 (elan toolchain)
```

## Release v2.0.0

<4,4,4>:48 pure-dyadic SLP & <5,5,5>:93 315-step integer SLP (r10-r12_codex). Added verified extension artifacts under `v2_update/` while preserving all earlier release files unchanged.
See [`v2_update/README.md`](v2_update/README.md) for verification instructions and exact bounds.
