# Independent Clean-Room Audit Summary

1. **Zero-Shared-Code Replay (`verify_all.py`)**: All 7 tensor witnesses and 5 exact SLPs (`4,096` / `15,625` Brent equations, rational `gamma_max`, `amp_sum`, `Ginf2`, `lcm_den`, `nnz_total`, stage op counts, and factored basis determinants `det(Phi_A)=-1/4, det(Phi_B)=1/4, det(Phi_C)=-1`) verified from scratch over exact `fractions.Fraction`.
2. **Standalone Lean `v4.36.0` Verification (`checks/lean_check.txt`)**: All 3 modules (`HenselObstruction4x4x4.lean`, `DyadicObstruction4x4x4.lean`, `SubspaceObstruction4x4x4.lean`) contain `0` forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`), compile standalone under `lean v4.36.0`, pass `leanchecker -v` kernel replay, and depend solely on `[propext, Classical.choice, Quot.sound]`.
3. **Scope Hygiene Applied**:
   - No `gamma_max = 132` (`lcm=2`) variant inside `accurate_261`'s De Groote orbit is claimed as a record.
   - Lean 4 theorems are explicitly stated as local/conditional obstructions on fixed $T_{\mathrm{res},16}$ (via $T_8$) and AlphaTensor-47, not global `<4,4,4>` rank lower bounds.
   - Pure-$\mathbb{Z}$ `<5,5,5>:93` highlights exact `nnz_total = 968` and the compiled `342`-op SLP.
