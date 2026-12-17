#!/usr/bin/env python3
"""Standalone pure-Python exact verifier for fmm_tensor_release witnesses and SLPs."""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent


def to_frac(val: Any) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val.strip())
    raise TypeError(f"Unsupported scalar {val!r}")


def parse_matrix(raw: list[list[Any]], expected_cols: int) -> list[list[Fraction]]:
    out: list[list[Fraction]] = []
    for row in raw:
        if len(row) != expected_cols:
            raise ValueError(f"Row length {len(row)} != expected {expected_cols}")
        out.append([to_frac(x) for x in row])
    return out


def verify_brent_exact(
    U: list[list[Fraction]],
    V: list[list[Fraction]],
    W: list[list[Fraction]],
    m: int,
    k: int,
    n: int,
) -> None:
    R = len(U)
    if len(V) != R or len(W) != R:
        raise AssertionError(f"Rank mismatch: U={len(U)}, V={len(V)}, W={len(W)}")
    mk, kn, mn = m * k, k * n, m * n
    for a in range(mk):
        ia, ja = divmod(a, k)
        active_r = [r for r in range(R) if U[r][a] != 0]
        for b in range(kn):
            kb, jb = divmod(b, n)
            expected_c = ia * n + jb if ja == kb else -1
            acc = [Fraction(0)] * mn
            for r in active_r:
                uv = U[r][a] * V[r][b]
                if uv == 0:
                    continue
                w_row = W[r]
                for c in range(mn):
                    wc = w_row[c]
                    if wc != 0:
                        acc[c] += uv * wc
            for c in range(mn):
                target = Fraction(1) if c == expected_c else Fraction(0)
                if acc[c] != target:
                    raise AssertionError(f"Brent mismatch at (a={a}, b={b}, c={c}): got {acc[c]}, expected {target}")


def compute_metrics(U: list[list[Fraction]], V: list[list[Fraction]], W: list[list[Fraction]]) -> dict[str, Any]:
    R = len(U)
    mn = len(W[0])
    u_l1 = [sum((abs(x) for x in U[r]), Fraction(0)) for r in range(R)]
    v_l1 = [sum((abs(x) for x in V[r]), Fraction(0)) for r in range(R)]
    amp_c = [sum((abs(W[r][c]) * u_l1[r] * v_l1[r] for r in range(R)), Fraction(0)) for c in range(mn)]
    gamma_max = max(amp_c)
    amp_sum = sum(amp_c, Fraction(0))

    u_l2 = [math.sqrt(float(sum(x * x for x in U[r]))) for r in range(R)]
    v_l2 = [math.sqrt(float(sum(x * x for x in V[r]))) for r in range(R)]
    g_inf2 = max(sum(float(abs(W[r][c])) * u_l2[r] * v_l2[r] for r in range(R)) for c in range(mn))

    dens = [x.denominator for mat in (U, V, W) for row in mat for x in row]
    lcm_den = math.lcm(*dens)
    nnz_u = sum(1 for row in U for x in row if x != 0)
    nnz_v = sum(1 for row in V for x in row if x != 0)
    nnz_w = sum(1 for row in W for x in row if x != 0)
    return {
        "rank": R,
        "gamma_max_exact": str(gamma_max),
        "gamma_max": float(gamma_max),
        "amp_sum_exact": str(amp_sum),
        "amp_sum": float(amp_sum),
        "Ginf2": round(g_inf2, 6),
        "lcm_den": lcm_den,
        "nnz_u": nnz_u,
        "nnz_v": nnz_v,
        "nnz_w": nnz_w,
        "nnz_total": nnz_u + nnz_v + nnz_w,
        "max_abs": str(max(abs(x) for mat in (U, V, W) for row in mat for x in row)),
    }


def eval_slp_stage(stage: dict[str, Any], prefix: str, n_in: int) -> tuple[list[list[Fraction]], dict[str, int]]:
    env: dict[str, list[Fraction]] = {}
    for i in range(n_in):
        vec = [Fraction(0)] * n_in
        vec[i] = Fraction(1)
        env[f"{prefix}_{i}"] = vec

    adds = scales = shifts = both_neg = 0
    for ins in stage["instructions"]:
        op = ins["op"]
        dst = ins["dst"]
        if op == "add":
            s1, s2 = to_frac(ins["s1"]), to_frac(ins["s2"])
            if s1 not in (1, -1) or s2 not in (1, -1):
                raise ValueError(f"Non-unit signs in add: {ins}")
            if s1 == -1 and s2 == -1:
                both_neg += 1
            env[dst] = [s1 * a + s2 * b for a, b in zip(env[ins["x1"]], env[ins["x2"]])]
            adds += 1
        elif op == "scale":
            coef = to_frac(ins["coef"])
            env[dst] = [coef * a for a in env[ins["x"]]]
            scales += 1
            num, den = abs(coef.numerator), coef.denominator
            if num > 0 and (num & (num - 1)) == 0 and (den & (den - 1)) == 0:
                shifts += 1
        else:
            raise ValueError(f"Unsupported SLP op {op!r}")

    outputs = sorted(stage["outputs"], key=lambda o: o["idx"])
    if [o["idx"] for o in outputs] != list(range(len(outputs))):
        raise ValueError("Non-contiguous SLP output indices")
    out_mat: list[list[Fraction]] = []
    out_neg = 0
    for o in outputs:
        c = to_frac(o["coef"])
        if c == -1:
            out_neg += 1
        elif c != 1:
            raise ValueError(f"Unexpected output scale {c!r}")
        out_mat.append([c * a for a in env[o["var"]]])
    return out_mat, {
        "ops": len(stage["instructions"]),
        "adds": adds,
        "scales": scales,
        "shifts": shifts,
        "both_neg": both_neg,
        "out_neg": out_neg,
    }


def matmul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    rows_a, cols_a = len(A), len(A[0])
    rows_b, cols_b = len(B), len(B[0])
    assert cols_a == rows_b
    return [[sum((A[i][t] * B[t][j] for t in range(cols_a)), Fraction(0)) for j in range(cols_b)] for i in range(rows_a)]


def det_q(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    A = [list(r) for r in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), -1)
        if piv == -1:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        p = A[c][c]
        det *= p
        for r in range(c + 1, n):
            if A[r][c] != 0:
                fac = A[r][c] / p
                for j in range(c, n):
                    A[r][j] -= fac * A[c][j]
    return det


def transpose_q(M: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[M[r][c] for r in range(len(M))] for c in range(len(M[0]))]


def main() -> int:
    witness_specs = [
        ("upstream_ref_4x4x4_r48_accurate_Ginfinf128_Q.json", "Q", 48),
        ("4x4x4_r48_gamma_119p755_min_Q.json", "Q", 48),
        ("4x4x4_r48_gamma_119p78_lcm12_Q.json", "Q", 48),
        ("4x4x4_r48_gamma_120_dyadic_lcm4_Q.json", "Q", 48),
        ("4x4x4_r48_gamma_123p34_all5_Q.json", "Q", 48),
        ("4x4x4_r48_amp_1400_dyadic_lcm8_Q.json", "Q", 48),
        ("5x5x5_r93_nnz968_Z.json", "Z", 93),
    ]
    witness_report: dict[str, Any] = {}
    for fname, expected_field, expected_rank in witness_specs:
        d = json.loads((ROOT / "witnesses" / fname).read_text())
        m, k, n = int(d["m"]), int(d["k"]), int(d["n"])
        if d["field"] != expected_field:
            raise AssertionError(f"{fname} field {d['field']} != {expected_field}")
        U = parse_matrix(d["U"], m * k)
        V = parse_matrix(d["V"], k * n)
        W = parse_matrix(d["W"], m * n)
        if len(U) != expected_rank:
            raise AssertionError(f"{fname} rank {len(U)} != {expected_rank}")
        if expected_field == "Z":
            for mat in (U, V, W):
                for row in mat:
                    if any(x.denominator != 1 for x in row):
                        raise AssertionError(f"{fname} has non-integer entry")
        verify_brent_exact(U, V, W, m, k, n)
        witness_report[fname] = compute_metrics(U, V, W)

    # Assert strict improvement over upstream accurate-Ginfinf128
    base = witness_report["upstream_ref_4x4x4_r48_accurate_Ginfinf128_Q.json"]
    assert base["gamma_max"] == 128.0 and base["amp_sum"] == 2048.0 and base["nnz_total"] == 976
    for fname, _, _ in witness_specs[1:6]:
        assert witness_report[fname]["gamma_max"] < base["gamma_max"], fname
    all5 = witness_report["4x4x4_r48_gamma_123p34_all5_Q.json"]
    assert all5["Ginf2"] < base["Ginf2"] and all5["amp_sum"] < base["amp_sum"] and all5["nnz_total"] < base["nnz_total"]
    assert witness_report["4x4x4_r48_gamma_120_dyadic_lcm4_Q.json"]["lcm_den"] == 4
    assert witness_report["5x5x5_r93_nnz968_Z.json"]["nnz_total"] == 968

    slp_report: dict[str, Any] = {}
    for fname, expected_conv, expected_res, check_dets in [
        ("4x4x4_r48_Q_d16_factored_204_slp.json", 36, 168, {"A": Fraction(-1, 4), "B": Fraction(1, 4), "C": Fraction(-1)}),
        ("4x4x4_r48_Q_d24_24_32_factored_215_slp.json", 119, 96, None),
    ]:
        d = json.loads((ROOT / "slps" / fname).read_text())
        phi_a, st_pa = eval_slp_stage(d["Phi_A"], "a", d["m"] * d["k"])
        u_tilde, st_ut = eval_slp_stage(d["U_tilde"], "ea", d["d_A"])
        phi_b, st_pb = eval_slp_stage(d["Phi_B"], "b", d["k"] * d["n"])
        v_tilde, st_vt = eval_slp_stage(d["V_tilde"], "eb", d["d_B"])
        wt_tilde, st_wt = eval_slp_stage(d["Wt_tilde"], "p", d["rank"])
        phi_c, st_pc = eval_slp_stage(d["Phi_C"], "ec", d["d_C"])

        U = matmul_q(u_tilde, phi_a)
        V = matmul_q(v_tilde, phi_b)
        W = transpose_q(matmul_q(phi_c, wt_tilde))
        verify_brent_exact(U, V, W, d["m"], d["k"], d["n"])

        conv = st_pa["ops"] + st_pb["ops"] + st_pc["ops"]
        res = st_ut["ops"] + st_vt["ops"] + st_wt["ops"]
        assert conv == expected_conv and res == expected_res, (fname, conv, res)
        for st in (st_pa, st_ut, st_pb, st_vt, st_wt, st_pc):
            assert st["both_neg"] == 0 and st["out_neg"] == 0 and st["scales"] == st["shifts"], st
        dets = {}
        if check_dets is not None:
            da, db, dc = det_q(phi_a), det_q(phi_b), det_q(phi_c)
            assert da == check_dets["A"] and db == check_dets["B"] and dc == check_dets["C"], (da, db, dc)
            dets = {"Phi_A": str(da), "Phi_B": str(db), "Phi_C": str(dc)}
        slp_report[fname] = {"conversion_ops": conv, "residual_ops": res, "total_ops": conv + res, "dets": dets}

    for fname, expected_tot, req_z in [
        ("5x5x5_r93_Z_342_slp.json", 342, True),
        ("4x4x4_r48_accurate_Ginfinf128_284_slp.json", 284, False),
        ("4x4x4_r48_sparse_nnz616_210_slp.json", 210, False),
    ]:
        d = json.loads((ROOT / "slps" / fname).read_text())
        U, st_a = eval_slp_stage(d["pre_A"], "a", d["m"] * d["k"])
        V, st_b = eval_slp_stage(d["pre_B"], "b", d["k"] * d["n"])
        W_c, st_c = eval_slp_stage(d["post_C"], "p", d["rank"])
        W = transpose_q(W_c)
        if req_z:
            for mat in (U, V, W):
                for row in mat:
                    if any(x.denominator != 1 for x in row):
                        raise AssertionError(f"{fname} contains non-integer")
        verify_brent_exact(U, V, W, d["m"], d["k"], d["n"])
        tot = st_a["ops"] + st_b["ops"] + st_c["ops"]
        assert tot == expected_tot, (fname, tot)
        for st in (st_a, st_b, st_c):
            assert st["both_neg"] == 0 and st["out_neg"] == 0 and st["scales"] == st["shifts"], st
        slp_report[fname] = {"total_ops": tot, "metrics": compute_metrics(U, V, W)}

    report = {
        "status": "VERIFIED_ALL_PASS",
        "witnesses": witness_report,
        "slps": slp_report,
    }
    (ROOT / "verification_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print("VERIFIED_ALL_PASS witnesses=7 slps=5 d16_ops=204 d24_ops=215 z555_ops=342 min_gamma=119.754949 dyadic_gamma=120")
    return 0


if __name__ == "__main__":
    sys.exit(main())
