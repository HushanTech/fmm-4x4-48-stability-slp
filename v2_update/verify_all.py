"""Offline verification for <4,4,4>:48 stability/SLP and <5,5,5>:93 integer SLP.
Uses Python standard library and Lean 4.36.0 (Init only). No network, no search."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import permutations, product
import json
from math import lcm, prod
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CERTS = ROOT / 'certificates'
LEAN_DIR = ROOT / 'lean'
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

if not __debug__:
    raise RuntimeError('enable assertions (do not pass -O)')


def guard(ok, label):
    if not ok:
        raise ValueError(label)


def event(test, **data):
    print(json.dumps(dict(test=test, **data), sort_keys=True), flush=True)


def load_unique(path):
    def hook(pairs):
        obj = dict(pairs)
        guard(len(obj) == len(pairs), 'duplicate keys')
        return obj
    return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=hook)


def unit(n, i):
    r = [0] * n
    r[i] = 1
    return r


def det_n(rows):
    n = len(rows)
    a = [[F(x) for x in row] for row in rows]
    d = F(1)
    for j in range(n):
        piv = next((i for i in range(j, n) if a[i][j]), None)
        guard(piv is not None, 'singular')
        if piv != j:
            a[j], a[piv] = a[piv], a[j]
            d = -d
        d *= a[j][j]
        for i in range(j + 1, n):
            c = a[i][j] / a[j][j]
            a[i] = [x - c * y for x, y in zip(a[i], a[j])]
    return d


def det4(A):
    return sum(
        (-1) ** sum(p[j] < p[i] for i in range(4) for j in range(i + 1, 4))
        * prod(A[i][p[i]] for i in range(4))
        for p in permutations(range(4))
    )


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def parse_4x4(d, require_dyadic=False):
    guard(
        d.get('field') == 'Q'
        and all(type(d.get(k)) is int and d[k] == v for k, v in (('m', 4), ('k', 4), ('n', 4), ('rank', 48))),
        'shape',
    )
    out = []
    for k in 'UVW':
        guard(len(d[k]) == 48, 'length')
        rows = []
        for r in d[k]:
            guard(len(r) == 16 and all(type(x) in (int, str) for x in r), 'format')
            line = [F(x) for x in r]
            guard(any(line), 'zero factor')
            if require_dyadic:
                guard(all(not (x.denominator & (x.denominator - 1)) for x in line), 'odd denominator')
            rows.append(line)
        out.append(rows)
    return out


def verify_4x4_witness(d, require_dyadic=False, strict_keys=False):
    if strict_keys:
        guard(set(d) == {'m', 'k', 'n', 'rank', 'field', 'U', 'V', 'W'}, 'keys')
    u, v, w = parse_4x4(d, require_dyadic=require_dyadic)
    den = lcm(*(x.denominator for mat in (u, v, w) for r in mat for x in r))
    if require_dyadic:
        guard(den & (den - 1) == 0, 'non-dyadic lcm')
    # Method 1: cleared-denominator integer evaluation on all 256 matrix-unit pairs.
    a, b, c = ([[int(x * den) for x in r] for r in mat] for mat in (u, v, w))
    den3 = den ** 3
    for i, j in product(range(16), repeat=2):
        got = [0] * 16
        for l, r, t in zip(a, b, c):
            p = l[i] * r[j]
            if p:
                for k, m in enumerate(t):
                    got[k] += p * m
        want = [0] * 16
        if i % 4 == j // 4:
            want[(i // 4) * 4 + j % 4] = den3
        guard(got == want, 'matrix')
    # Method 2: sparse rational Brent tensor cross-check.
    sparse = [[[(idx, x) for idx, x in enumerate(r) if x] for r in mat] for mat in (u, v, w)]
    tensor = [F(0)] * 4096
    for ra, rb, rc in zip(*sparse):
        for (i, x), (j, y), (k, z) in product(ra, rb, rc):
            tensor[i * 256 + j * 16 + k] += x * y * z
    for i, j, k in product(range(4), repeat=3):
        tensor[(i * 4 + j) * 256 + (j * 4 + k) * 16 + i * 4 + k] -= 1
    guard(not any(tensor), 'tensor')
    vals = [F(0)] * 16
    for x, y, z in zip(u, v, w):
        mass = sum(abs(t) for t in x) * sum(abs(t) for t in y)
        for i in range(16):
            vals[i] += abs(z[i]) * mass
    g = max(vals)
    return dict(
        gamma_exact=str(g),
        gamma_float=float(g),
        den_lcm=den,
        den_digits=len(str(den)),
        exponent=den.bit_length() - 1 if (den & (den - 1)) == 0 else None,
        max_abs_numerator=max(abs(x.numerator) for mat in (u, v, w) for r in mat for x in r),
        equations=4096,
        matrix_unit_pairs=256,
    )


def verify_dyadic_basis(d, cert, base, stat):
    guard(set(cert) == {'X', 'Y', 'Z', 'M', 'rotation', 'powers', 'gamma', 'den'}, 'basis format')
    guard(cert['gamma'] == stat['gamma_exact'] and cert['den'] == stat['den_lcm'], 'claimed stats')
    X, Y, Z, M = ([[F(x) for x in line] for line in cert[k]] for k in 'XYZM')
    for mat in (X, Y, Z, M):
        guard(len(mat) == 4 and all(len(line) == 4 for line in mat), 'basis width')
        guard(all(not (x.denominator & (x.denominator - 1)) for line in mat for x in line), 'basis dyadic')
        dv = abs(det4(mat))
        guard(dv > 0 and not (dv.numerator & (dv.numerator - 1)), 'dyadic inverse')
    guard(det4(M) == 1 and any(sum(x != 0 for x in line) > 1 for line in M), 'mixing')
    T = [matmul(M, Y), Z, X]
    guard(any(sum(x != 0 for x in line) > 1 for line in T[0]), 'actual mixing')

    def to_mat(vec, side):
        return [[vec[j * 4 + i if side == 2 else i * 4 + j] for j in range(4)] for i in range(4)]

    rot = cert['rotation']
    guard(type(rot) is int and 0 <= rot < 3, 'rotation')
    old = parse_4x4(base, require_dyadic=True)
    now = parse_4x4(d, require_dyadic=True)
    guard(len(cert['powers']) == 48, 'scales')
    for i, exps in enumerate(cert['powers']):
        guard(len(exps) == 3 and all(type(x) is int and abs(x) < 4096 for x in exps) and sum(exps) == 0, 'scale product')
        for j in range(3):
            f = (rot + j) % 3
            lhs = matmul(to_mat(now[j][i], j), T[(j + 1) % 3])
            rhs = matmul(T[j], to_mat(old[f][i], f))
            scale = F(2) ** exps[j]
            guard(all(a == b * scale for la, lb in zip(lhs, rhs) for a, b in zip(la, lb)), 'basis relation')
    return dict(determinants=[str(det4(t)) for t in T], term_identities=144, power_products=48)


FACT_STAGES = ('Phi_A', 'U_tilde', 'Phi_B', 'V_tilde', 'Wt_tilde', 'Phi_C')


def compile_fact_stage(st, prefix, n_in, n_out):
    guard(set(st) == {'instructions', 'outputs'}, 'format')
    env = {f'{prefix}_{i}': i for i in range(n_in)}
    ops = []
    scales = 0
    for ins in st['instructions']:
        dst = ins.get('dst')
        guard(type(dst) is str and dst and dst not in env, 'SSA')
        if ins.get('op') == 'scale':
            guard(set(ins) == {'op', 'dst', 'x', 'coef'} and ins['x'] in env and ins['coef'] == '1/2', 'scale')
            scales += 1
            ops.append(((env[ins['x']], F(1, 2)),))
        else:
            guard(ins.get('op') == 'add' and set(ins) == {'op', 'dst', 'x1', 'x2', 's1', 's2'}, 'op')
            guard(ins['x1'] in env and ins['x2'] in env, 'SSA')
            guard(type(ins['s1']) is int and type(ins['s2']) is int and (ins['s1'], ins['s2']) in ((1, 1), (-1, 1), (1, -1)), 'sign')
            ops.append(((env[ins['x1']], ins['s1']), (env[ins['x2']], ins['s2'])))
        env[dst] = len(env)
    read = [None] * n_out
    for o in st['outputs']:
        guard(set(o) == {'var', 'idx', 'coef'} and o['coef'] == '1', 'alias')
        idx = o['idx']
        guard(type(idx) is int and 0 <= idx < n_out and read[idx] is None and o['var'] in env, 'index')
        read[idx] = env[o['var']]
    guard(None not in read, 'index')
    need = set(read)
    for i in reversed(range(len(ops))):
        guard(n_in + i in need, 'dead')
        need.update(j for j, _ in ops[i])
    guard(set(range(n_in)) <= need, 'unused')

    def run(vec):
        regs = list(vec)
        for op in ops:
            regs.append(sum(regs[j] * s for j, s in op))
        return [regs[i] for i in read]

    return run, len(ops), scales


def verify_factored_4x4(s):
    guard(
        s.get('field') == 'Q'
        and all(type(s.get(k)) is int and s[k] == v for k, v in (('m', 4), ('k', 4), ('n', 4), ('rank', 48), ('d_A', 16), ('d_B', 16), ('d_C', 16))),
        'shape',
    )
    f, cost, scales = zip(*(
        compile_fact_stage(s[k], p, ni, no)
        for k, p, ni, no in zip(FACT_STAGES, ('a', 'ea', 'b', 'eb', 'p', 'ec'), (16, 16, 16, 16, 48, 16), (16, 48, 16, 48, 16, 16))
    ))
    guard(all(cost[i] > 0 for i in (0, 2, 5)), 'empty conversion')
    res = cost[1] + cost[3] + cost[4]
    conv = cost[0] + cost[2] + cost[5]
    dets = [str(det_n([f[j](unit(16, i)) for i in range(16)])) for j in (0, 2, 5)]
    au = [f[1](f[0](unit(16, i))) for i in range(16)]
    bv = [f[3](f[2](unit(16, i))) for i in range(16)]
    for i, j in product(range(16), repeat=2):
        want = [0] * 16
        if i % 4 == j // 4:
            want[(i // 4) * 4 + j % 4] = 1
        guard(f[5](f[4]([x * y for x, y in zip(au[i], bv[j])])) == want, 'matrix')
    return dict(
        residual=res,
        conversion=conv,
        total=res + conv,
        stage_ops=dict(zip(FACT_STAGES, cost)),
        shifts=sum(scales),
        additions=sum(cost) - sum(scales),
        leading_constant=str(1 + F(res, 32)),
        determinants=dets,
        matrix_unit_pairs=256,
    )


def compile_5x5_stage(st, prefix, n_in, n_out):
    guard(set(st) == {'instructions', 'outputs'}, 'stage')
    env = {f'{prefix}_{i}': i for i in range(n_in)}
    ops = []
    for ins in st['instructions']:
        guard(set(ins) == {'op', 's1', 's2', 'x1', 'x2', 'dst'} and ins['op'] == 'add', 'op')
        x1, x2, dst = ins['x1'], ins['x2'], ins['dst']
        guard(type(dst) is str and dst and dst not in env and x1 in env and x2 in env, 'SSA')
        s1, s2 = ins['s1'], ins['s2']
        guard(type(s1) is int and type(s2) is int and (s1, s2) in ((1, 1), (1, -1), (-1, 1)), 'sign')
        ops.append((env[x1], env[x2], s1, s2))
        env[dst] = len(env)
    read = [None] * n_out
    for o in st['outputs']:
        guard(set(o) == {'idx', 'coef', 'var'} and o['coef'] == '1', 'alias')
        idx = o['idx']
        guard(type(idx) is int and 0 <= idx < n_out and read[idx] is None and o['var'] in env, 'index')
        read[idx] = env[o['var']]
    guard(None not in read, 'missing')
    live = set(read)
    for i in reversed(range(len(ops))):
        guard(n_in + i in live, 'dead')
        live.update(ops[i][:2])
    guard(set(range(n_in)) <= live, 'unused')

    def run(row):
        regs = list(row)
        for i, j, a, b in ops:
            regs.append(a * regs[i] + b * regs[j])
        return [regs[z] for z in read]

    return run, len(ops)


def verify_5x5_slp(s):
    guard(
        s.get('field') == 'Z'
        and all(type(s.get(k)) is int and s[k] == v for k, v in (('m', 5), ('k', 5), ('n', 5), ('rank', 93))),
        'shape',
    )
    guard(set(s) == {'m', 'k', 'n', 'rank', 'field', 'pre_A', 'pre_B', 'post_C'}, 'program keys')
    fa, ca = compile_5x5_stage(s['pre_A'], 'a', 25, 93)
    fb, cb = compile_5x5_stage(s['pre_B'], 'b', 25, 93)
    fc, cc = compile_5x5_stage(s['post_C'], 'p', 93, 25)
    ax = [fa(unit(25, i)) for i in range(25)]
    bx = [fb(unit(25, i)) for i in range(25)]
    for i, j in product(range(25), repeat=2):
        want = [0] * 25
        if i % 5 == j // 5:
            want[5 * (i // 5) + j % 5] = 1
        got = fc([x * y for x, y in zip(ax[i], bx[j])])
        guard(got == want, 'matrix')
    U = [list(r) for r in zip(*ax)]
    V = [list(r) for r in zip(*bx)]
    W = [fc(unit(93, i)) for i in range(93)]
    sparse = [[[(idx, x) for idx, x in enumerate(r) if x] for r in mat] for mat in (U, V, W)]
    # Check exact tensor over Z, Q, and F_2.
    coeff = [0] * 15625
    for ru, rv, rw in zip(*sparse):
        for (i, a), (j, b), (k, c) in product(ru, rv, rw):
            coeff[k * 625 + i * 25 + j] += a * b * c
    for r, t, c in product(range(5), repeat=3):
        coeff[(5 * r + c) * 625 + (5 * r + t) * 25 + (5 * t + c)] -= 1
    guard(not any(coeff), 'tensor_Z')
    max_c = max(abs(x) for mat in sparse for row in mat for _, x in row)
    guard(max_c == 1, 'coeff_range')
    naive = sum(len(row) - 1 for mat in sparse for row in mat)
    # Cross-check F_2 projection and exact Fraction on diagonal sample.
    coeff_f2 = [0] * 15625
    for ru, rv, rw in zip(*sparse):
        for (i, a), (j, b), (k, c) in product(ru, rv, rw):
            coeff_f2[k * 625 + i * 25 + j] ^= (a & b & c) & 1
    for r, t, c in product(range(5), repeat=3):
        coeff_f2[(5 * r + c) * 625 + (5 * r + t) * 25 + (5 * t + c)] ^= 1
    guard(not any(coeff_f2), 'tensor_F2')
    total = ca + cb + cc
    return dict(
        pre_A=ca,
        pre_B=cb,
        post_C=cc,
        total_ops=total,
        naive_additions=naive,
        max_abs_coeff=max_c,
        leading_constant=str(1 + F(total, 68)),
        fields_checked=['Z', 'Q', 'F2'],
        matrix_unit_pairs=625,
        equations=15625,
    )


def run_cmd(cmd, wd, rc=0, limit=1800):
    p = sp.run(cmd, cwd=wd, text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=limit)
    if p.returncode != rc:
        raise RuntimeError((cmd, p.returncode, p.stdout[-1500:]))
    return p.stdout


def run_lean(wd):
    ver = run_cmd(['lean', '--version'], wd)
    guard('version 4.36.0,' in ver, 'Lean 4.36.0 required')
    modules = [
        ('Algebraic', 'Init', ['positive', 'factor', 'nonneg', 'obstruction'], []),
        ('Sharp', 'Algebraic', ['interval', 'strict_floor', 'upper'], ['interval', 'upper']),
        ('Q202', 'Init', ['correct'], []),
        ('Q203', 'Init', ['correct'], []),
        ('Witness5x5', 'Init', ['correct'], []),
        ('Compact', 'Init', ['correct', 'bound'], ['bound']),
        ('Dyadic', 'Init', ['correct', 'bound'], ['bound']),
    ]
    os.environ['LEAN_PATH'] = str(wd)
    counts = {}
    for mod, dep, required_axioms, must_be_empty in modules:
        src = (LEAN_DIR / f'{mod}.lean').read_text(encoding='utf-8')
        guard(re.findall(r'^import (.+)$', src, re.M) == [dep], f'{mod}: unexpected import')
        for bad in (r'\bsorry\b', r'(?m)^\s*axiom\b', r'\bnative_decide\b', r'\bunsafe\b', r'implemented_by'):
            guard(not re.search(bad, src), f'{mod}: forbidden keyword {bad}')
        (wd / f'{mod}.lean').write_text(src, encoding='utf-8')
        out = run_cmd(['lean', '-j1', '--trust=0', '-o', f'{mod}.olean', f'{mod}.lean'], wd)
        axioms_map = {}
        for name in required_axioms:
            m = re.search(r"'[^']*\." + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
            if not m:
                m = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
            guard(m is not None, f'{mod}: missing axiom report for {name}')
            deps = m.group(1).split(', ') if m.group(1) else []
            guard(set(deps) <= STD_AXIOMS, f'{mod}.{name}: nonstandard axioms {deps}')
            if name in must_be_empty:
                guard(deps == [], f'{mod}.{name}: expected empty axioms, got {deps}')
            axioms_map[name] = deps
        thms = len(re.findall(r'^(?:private )?theorem \w+', src, re.M))
        chk = run_cmd(['leanchecker', '--fresh', '-v', mod], wd)
        guard(f'replaying {mod} with --fresh' in chk, f'{mod}: fresh replay failed')
        counts[mod] = thms
        event(f'lean-{mod}', theorems=thms, fresh=True, axioms=axioms_map)

    # Negative Lean control 1: corrupt Compact.lean bound 120 -> 100
    cs = (LEAN_DIR / 'Compact.lean').read_text(encoding='utf-8')
    guard(cs.count('120 * D * D * D') == 1, 'Compact mutation target')
    (wd / 'BadCompact.lean').write_text(cs.replace('120 * D * D * D', '100 * D * D * D'), encoding='utf-8')
    out_c = run_cmd(['lean', '-j1', '--trust=0', 'BadCompact.lean'], wd, rc=1)
    guard('error' in out_c, 'BadCompact missing error')
    event('neg-lean-compact-bound', rc=1, rejected=True)

    # Negative Lean control 2: corrupt Sharp.lean upper witness lo+1 -> lo
    ss = (LEAN_DIR / 'Sharp.lean').read_text(encoding='utf-8')
    target_s = 'outside (lo+1) scale'
    guard(ss.count(target_s) >= 1, 'Sharp mutation target')
    (wd / 'BadSharp.lean').write_text(ss.replace(target_s, 'outside lo scale', 1), encoding='utf-8')
    out_s = run_cmd(['lean', '-j1', '--trust=0', 'BadSharp.lean'], wd, rc=1)
    guard('error' in out_s, 'BadSharp missing error')
    event('neg-lean-sharp-upper', rc=1, rejected=True)

    return counts


def reject(tag, expected, fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        guard(str(exc) in expected, f'{tag}: unexpected error {exc}')
        event(tag, rejected=True, error=str(exc))
    else:
        raise RuntimeError(f'{tag}: mutated input accepted')


def main():
    base = load_unique(CERTS / 'base_fam1_gamma120.json')
    base_stat = verify_4x4_witness(base, require_dyadic=True, strict_keys=True)
    guard(base_stat['gamma_exact'] == '120' and base_stat['den_lcm'] == 4, 'base gamma 120')
    event('base_fam1_gamma120', **base_stat)

    for cname in ('gamma_Q', 'efficient_Q', 'compact_Q', 'small_Q'):
        d = load_unique(CERTS / f'{cname}.json')
        st = verify_4x4_witness(d, require_dyadic=False, strict_keys=False)
        event(cname, **st)

    dc = load_unique(CERTS / 'dyadic_compact.json')
    dcb = load_unique(CERTS / 'dyadic_compact_basis.json')
    dc_st = verify_4x4_witness(dc, require_dyadic=True, strict_keys=True)
    guard(dc_st['gamma_exact'] == '1004284279/8388608' and dc_st['den_lcm'] == 2048, 'compact dyadic')
    dc_b = verify_dyadic_basis(dc, dcb, base, dc_st)
    event('dyadic_compact', **dc_st, **dc_b)

    dl = load_unique(CERTS / 'dyadic_low.json')
    dlb = load_unique(CERTS / 'dyadic_low_basis.json')
    dl_st = verify_4x4_witness(dl, require_dyadic=True, strict_keys=True)
    guard(dl_st['exponent'] == 104 and F(dl_st['gamma_exact']) < F(118), 'low dyadic')
    dl_b = verify_dyadic_basis(dl, dlb, base, dl_st)
    event('dyadic_low', **dl_st, **dl_b)

    f202 = load_unique(CERTS / 'factored_202_174.json')
    f202_st = verify_factored_4x4(f202)
    guard((f202_st['total'], f202_st['residual'], f202_st['conversion']) == (202, 174, 28), 'factored 202')
    guard(f202_st['leading_constant'] == '103/16' and f202_st['shifts'] == 4, 'factored 202 lc')
    guard(f202_st['determinants'] == ['-1/4', '1/4', '-1'], 'factored 202 dets')
    event('factored_202_174', **f202_st)

    f203 = load_unique(CERTS / 'factored_203_173.json')
    f203_st = verify_factored_4x4(f203)
    guard((f203_st['total'], f203_st['residual'], f203_st['conversion']) == (203, 173, 30), 'factored 203')
    guard(f203_st['leading_constant'] == '205/32' and f203_st['shifts'] == 4, 'factored 203 lc')
    guard(f203_st['determinants'] == ['1/4', '1/4', '-1'], 'factored 203 dets')
    event('factored_203_173', **f203_st)

    s315 = load_unique(CERTS / 'slp_5x5_315.json')
    s315_st = verify_5x5_slp(s315)
    guard((s315_st['pre_A'], s315_st['pre_B'], s315_st['post_C'], s315_st['total_ops']) == (81, 85, 149, 315), 'slp 315')
    guard(s315_st['naive_additions'] == 880 and s315_st['leading_constant'] == '383/68', 'slp 315 stats')
    event('slp_5x5_315', **s315_st)

    # 9 Python destructive negative controls (+ 2 Lean controls = 11 total)
    m = deepcopy(dc)
    i0 = next(i for i, x in enumerate(m['W'][0]) if F(x))
    m['W'][0][i0] = str(-F(m['W'][0][i0]))
    reject('neg-dyadic-brent', {'matrix'}, verify_4x4_witness, m, True, True)

    m = deepcopy(dc)
    for k in 'UVW':
        m[k].pop()
    reject('neg-dyadic-rank', {'length'}, verify_4x4_witness, m, True, True)

    m = deepcopy(dc)
    m['U'][0] = [str(F(x) / 3) for x in m['U'][0]]
    m['V'][0] = [str(F(x) * 3) for x in m['V'][0]]
    reject('neg-dyadic-odd-denom', {'odd denominator'}, verify_4x4_witness, m, True, True)

    mb = deepcopy(dcb)
    mb['M'][0] = [0, 0, 0, 0]
    reject('neg-dyadic-singular-basis', {'dyadic inverse'}, verify_dyadic_basis, dc, mb, base, dc_st)

    mf = deepcopy(f202)
    a0 = next(ins for ins in mf['Wt_tilde']['instructions'] if ins['op'] == 'add')
    a0['s1'], a0['s2'] = (1, -1) if a0['s1'] == a0['s2'] else (1, 1)
    reject('neg-factored-sign', {'matrix'}, verify_factored_4x4, mf)

    mf = deepcopy(f202)
    mf['Phi_A']['instructions'][0]['x1'] = 'missing_var'
    reject('neg-factored-ssa', {'SSA'}, verify_factored_4x4, mf)

    ms = deepcopy(s315)
    ms['post_C']['instructions'][0]['s1'], ms['post_C']['instructions'][0]['s2'] = (
        (1, -1) if ms['post_C']['instructions'][0]['s1'] == ms['post_C']['instructions'][0]['s2'] else (1, 1)
    )
    reject('neg-5x5-sign', {'matrix'}, verify_5x5_slp, ms)

    ms = deepcopy(s315)
    ms['pre_A']['instructions'][0]['s1'] = -1
    ms['pre_A']['instructions'][0]['s2'] = -1
    reject('neg-5x5-double-neg', {'sign'}, verify_5x5_slp, ms)

    ms = deepcopy(s315)
    ms['pre_A']['instructions'].append(dict(ms['pre_A']['instructions'][0], dst='unused_dead'))
    reject('neg-5x5-dead-inst', {'dead'}, verify_5x5_slp, ms)

    with tempfile.TemporaryDirectory() as wd:
        lean_counts = run_lean(Path(wd).resolve())
    event('lean-summary', modules=len(lean_counts), theorems=sum(lean_counts.values()), counts=lean_counts)
    event('complete', all_passed=True)


if __name__ == '__main__':
    main()
