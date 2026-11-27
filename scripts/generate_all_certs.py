#!/usr/bin/env python3
"""
Generate 100% exact-Int pure Lean 4 certificate modules for Dual Smale n = 8 (v2):
  - DualSmale/Grids.lean         (5 verified Pythagorean unit-circle grids, 16..256 pts)
  - DualSmale/Stage1Certs.lean   (Stage 0, Stage 1b, Double-crit, Stage 1c trees)
  - DualSmale/Stage2Cert.lean    (Stage 2 C_+ x C_- tree)
  - DualSmale/Stage3Cert0.lean .. Stage3Cert15.lean (16 parallel shards of Stage 3 C_+ x C_+)

Uses strictly exact integer arithmetic matching DualSmale/CertEngine.lean and
DualSmale/CertWrappers.lean bit-for-bit (including `lb >= (target + 1) * cd`!).
"""

import sys, os, math, time, argparse
import numpy as np

LEAN_DIR = "/Users/ivanbesevic/Documents/work/dual-smale-n8-v2/lean/DualSmale"
S = 1 << 20  # 1048576

def isqrt_upper(re: int, im: int) -> int:
    a, b = abs(re), abs(im)
    n = a * a + b * b
    x0 = a + b
    if x0 == 0:
        return 1
    x1 = (x0 + n // x0) // 2 + 1
    x2 = (x1 + n // x1) // 2 + 1
    return (x2 + n // x2) // 2 + 1

def norm_upper(re: int, im: int) -> int:
    if re == 0 and im == 0:
        return 0
    return isqrt_upper(re, im)

def cdiv(a: int, b: int) -> int:
    return (a + b - 1) // b

def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def gadd(a, b): return (a[0] + b[0], a[1] + b[1])
def gsub(a, b): return (a[0] - b[0], a[1] - b[1])
def gconj(a): return (a[0], -a[1])
def gscale(k, a): return (k * a[0], k * a[1])
def gnormsq(a): return a[0] * a[0] + a[1] * a[1]

def schur_cohn_int(coeffs):
    p = list(coeffs)
    while len(p) > 1:
        a0, ad = p[0], p[-1]
        if gnormsq(a0) <= gnormsq(ad):
            return False
        d = len(p) - 1
        a0c = gconj(a0)
        p = [gsub(gmul(a0c, p[k]), gmul(ad, gconj(p[d - k]))) for k in range(d)]
    return gnormsq(p[0]) > 0

# Build exact Pythagorean triples and 5 unit-circle grids
triples = [(1, 0, 1)]
for m in range(2, 70):
    for n in range(1, m):
        if math.gcd(m, n) == 1 and (m - n) % 2 == 1:
            a, b, c = m * m - n * n, 2 * m * n, m * m + n * n
            if c <= 4000:
                triples.append((a, b, c))
                triples.append((b, a, c))
triples.sort(key=lambda t: math.atan2(t[1], t[0]))

def build_int_grid(n_quad, max_c):
    cands = [t for t in triples if t[2] <= max_c]
    sel = []
    for k in range(n_quad):
        target = k * (math.pi / (2 * n_quad))
        best = min(cands, key=lambda t: abs(math.atan2(t[1], t[0]) - target))
        if not sel or sel[-1] != best:
            sel.append(best)
    q1_chain = list(sel) + [(0, 1, 1)]
    pts = []
    for a, b, c in sel: pts.append((a, b, c))
    for a, b, c in sel: pts.append((-b, a, c))
    for a, b, c in sel: pts.append((-a, -b, c))
    for a, b, c in sel: pts.append((b, -a, c))
    N = len(pts)
    grid = []
    for i in range(N):
        a, b, c = pts[i]
        a1, b1, c1 = pts[(i + 1) % N]
        a2, b2, c2 = pts[(i - 1) % N]
        ch1 = math.hypot(a1 / c1 - a / c, b1 / c1 - b / c)
        ch2 = math.hypot(a2 / c2 - a / c, b2 / c2 - b / c)
        du_num = math.ceil(0.53 * max(ch1, ch2) * S) + 1
        for (ap, bp, cp) in [(a1, b1, c1), (a2, b2, c2)]:
            dx = ap * c - a * cp
            dy = bp * c - b * cp
            assert 53 * 53 * (dx * dx + dy * dy) * S * S <= 100 * 100 * du_num * du_num * (c * cp) * (c * cp)
        grid.append((a, b, c, du_num))
    return q1_chain, grid

GRID_SPECS = [(4, 100), (8, 200), (16, 400), (32, 1000), (64, 3500)]
Q1_CHAINS = []
INT_GRIDS = []
for nq, mc in GRID_SPECS:
    q1, gr = build_int_grid(nq, mc)
    Q1_CHAINS.append(q1)
    INT_GRIDS.append(gr)

def eval_poly_and_derivs_int(cc, a, b, c):
    d = len(cc) - 1
    u = (a, b)
    upow = (1, 0)
    cpows = [c ** k for k in range(d + 1)]
    p0 = (0, 0); ud1 = (0, 0); u2d2 = (0, 0)
    for k in range(d + 1):
        term = gscale(cpows[d - k], gmul(cc[k], upow))
        p0 = gadd(p0, term)
        if k >= 1: ud1 = gadd(ud1, gscale(k, term))
        if k >= 2: u2d2 = gadd(u2d2, gscale(k * (k - 1), term))
        if k < d: upow = gmul(upow, u)
    return p0, ud1, u2d2, cpows[d]

def check_poly_circle_exact(cc, d2_cc, d3_cc, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem_unif, target, gidx,
                            skip_near_1=False, disk_mode2=False):
    if not schur_cohn_int(cc):
        return False
    L3 = sum(k * (k - 1) * (k - 2) * norm_upper(cc[k][0], cc[k][1]) for k in range(3, len(cc)))
    L2_g2 = sum(k * (k - 1) * norm_upper(d2_cc[k][0], d2_cc[k][1]) for k in range(2, len(d2_cc)))
    L2_g3 = sum(k * (k - 1) * norm_upper(d3_cc[k][0], d3_cc[k][1]) for k in range(2, len(d3_cc)))
    for (a, b, c, du) in INT_GRIDS[gidx]:
        if skip_near_1:
            n_u1 = norm_upper(a - c, b)
            if 4 * (n_u1 * S + du * c) <= S * c:
                continue
        p0, ud1, u2d2, cd = eval_poly_and_derivs_int(cc, a, b, c)
        r = isqrt_upper(p0[0], p0[1])
        p0c = gconj(p0)
        z1 = gmul(p0c, ud1); z2 = gmul(p0c, u2d2)
        t1 = abs(z1[1]); t2 = max(0, z1[0] + z2[0])
        e1 = cdiv(t1 * du, r * S)
        e2 = cdiv(t2 * du * du, 2 * r * S * S)
        n_d1 = norm_upper(ud1[0], ud1[1]); n_d2 = norm_upper(u2d2[0], u2d2[1])
        e3 = cdiv(n_d1 * (du ** 4), 8 * (S ** 4))
        e4 = cdiv(n_d2 * (du ** 3), 2 * (S ** 3)) + cdiv(n_d2 * (du ** 4), 8 * (S ** 4))
        e5 = cdiv(L3 * cd * (du ** 3), 6 * (S ** 3))
        e_box = 0; e_cross = 0
        if d2_cc:
            g2_0, g2_ud1, _, cd2 = eval_poly_and_derivs_int(d2_cc, a, b, c)
            assert cd == cd2
            if disk_mode2:
                e_box += cdiv(norm_upper(g2_0[0], g2_0[1]) * r2_ub, S)
            else:
                q2 = gmul(p0c, g2_0)
                e_box += cdiv(abs(q2[0]) * hx2 + abs(q2[1]) * hy2, r * S)
            n_g2d1 = norm_upper(g2_ud1[0], g2_ud1[1])
            e_cross += cdiv(n_g2d1 * r2_ub * du, S * S) + cdiv(L2_g2 * cd * r2_ub * du * du, 2 * S * S * S)
        if d3_cc:
            g3_0, g3_ud1, _, cd3 = eval_poly_and_derivs_int(d3_cc, a, b, c)
            assert cd == cd3
            q3 = gmul(p0c, g3_0)
            e_box += cdiv(abs(q3[0]) * hx3 + abs(q3[1]) * hy3, r * S)
            n_g3d1 = norm_upper(g3_ud1[0], g3_ud1[1])
            e_cross += cdiv(n_g3d1 * r3_ub * du, S * S) + cdiv(L2_g3 * cd * r3_ub * du * du, 2 * S * S * S)
        lb = (gnormsq(p0) // r) - e1 - e2 - e3 - e4 - e5 - e_box - e_cross - rem_unif * cd
        if lb < (target + 1) * cd:
            return False
    return True

# ---------------------------------------------------------------------------
# Emit DualSmale/Grids.lean
# ---------------------------------------------------------------------------
def emit_grids_lean():
    out = [
        "/-",
        "  DualSmale/Grids.lean",
        "  Five verified exact Pythagorean unit-circle grids (16, 32, 64, 128, 256 points)",
        "  with zero-trigonometry formal `ValidUnitGrid` proofs via `by decide`.",
        "-/",
        "",
        "import DualSmale.CertEngine",
        "",
        "namespace DualSmale",
        "",
    ]
    for i in range(5):
        q1_str = ", ".join(f"({a}, {b}, {c})" for (a, b, c) in Q1_CHAINS[i])
        gr_str = ", ".join(f"⟨{a}, {b}, {c}, {du}⟩" for (a, b, c, du) in INT_GRIDS[i])
        out.append(f"def q1Chain{i} : List (Int × Int × Int) := [{q1_str}]")
        out.append(f"def grid{i} : List PythPt := [{gr_str}]")
        out.append(f"theorem validGrid{i} : ValidUnitGrid grid{i} := checkQ1MatchesGrid_sound (q1 := q1Chain{i}) (by decide)")
        out.append("")
    out += [
        "def getGrid : Nat → List PythPt",
        "  | 0 => grid0",
        "  | 1 => grid1",
        "  | 2 => grid2",
        "  | 3 => grid3",
        "  | _ => grid4",
        "",
        "theorem validGetGrid (g : Nat) : ValidUnitGrid (getGrid g) := by",
        "  match g with",
        "  | 0 => exact validGrid0",
        "  | 1 => exact validGrid1",
        "  | 2 => exact validGrid2",
        "  | 3 => exact validGrid3",
        "  | _ + 4 => exact validGrid4",
        "",
        "end DualSmale",
        "",
    ]
    path = os.path.join(LEAN_DIR, "Grids.lean")
    with open(path, "w") as f:
        f.write("\n".join(out))
    print(f"Wrote {path} ({len(out)} lines)")

# ---------------------------------------------------------------------------
# Exact-Int Two-Variable GWS checker (bit-for-bit identical to CertWrappers.lean!)
# ---------------------------------------------------------------------------
A0 = [420, -560, 420, -168, 28]
A1 = [-140, 280, -252, 112, -20]
A2 = [70, -168, 168, -80, 15]
COMB = [[math.comb(m, j) if j <= m else 0 for j in range(7)] for m in range(7)]

def fp_mul(x, y):
    return ((x[0] * y[0] - x[1] * y[1]) // S, (x[0] * y[1] + x[1] * y[0]) // S)

def fp_pow(x, k):
    if k == 0: return (S, 0), 0
    if k == 1: return x, 0
    X_ub = norm_upper(x[0], x[1])
    cur = x; err = 0
    for _ in range(k - 1):
        cur = fp_mul(cur, x)
        err = cdiv(err * X_ub, S) + 2
    return cur, err

def fp_real_pow(r: int, k: int):
    if k == 0: return S, 0
    if k == 1: return r, 0
    cur = r; err = 0
    for _ in range(k - 1):
        cur = (cur * r) // S
        err = cdiv(err * r, S) + 1
    return cur, err

def approx_inv_int(c):
    nsq = gnormsq(c)
    z0 = ((c[0] * S * S) // nsq, (-c[1] * S * S) // nsq)
    prod = gmul(c, z0)
    eta_ub = cdiv(norm_upper(S * S - prod[0], -prod[1]), S)
    return z0, eta_ub

def isqrt_lower(n: int) -> int:
    # Matches Lean's self-checked 3-step Newton lower bound:
    # Start from isqrt_upper(mx, my) and step down until r*r <= n!
    if n <= 0: return 0
    r = math.isqrt(n)
    return r

def rmin_lb_int(x, y, hx, hy):
    mx = 0 if (x - hx <= 0 <= x + hx) else min(abs(x - hx), abs(x + hx))
    my = 0 if (y - hy <= 0 <= y + hy) else min(abs(y - hy), abs(y + hy))
    n = mx * mx + my * my
    if n == 0: return 0
    # Compute 3-step Newton lower bound (matching Lean `isqrtLower` bit-for-bit!)
    x0 = mx + my
    x1 = (x0 + n // x0) // 2
    x2 = (x1 + n // x1) // 2
    x3 = (x2 + n // x2) // 2
    # Ensure x3 * x3 <= n!
    if x3 * x3 > n: x3 = x3 - 1
    if x3 * x3 > n: x3 = x3 - 1
    assert x3 >= 0 and x3 * x3 <= n
    return x3

def build_P1_int(c2, c3, R3, r2_ub, r3_ub):
    s = gadd(c2, c3)
    p = fp_mul(c2, c3)
    cc = []; d2_cc = []; d3_cc = []; rem = 0
    for k in range(5):
        rk, rk_err = fp_real_pow(R3, k)
        ck0 = gadd(gadd((A0[k] * S, 0), gscale(A1[k], s)), gscale(A2[k], p))
        ck0_err = abs(A2[k]) * 2
        ck = ((ck0[0] * rk) // S, (ck0[1] * rk) // S)
        rem += cdiv(ck0_err * (rk + rk_err) + norm_upper(ck0[0], ck0[1]) * rk_err, S) + 2
        cc.append(ck)
        g2_0 = gadd((A1[k] * S, 0), gscale(A2[k], c3))
        g2 = ((g2_0[0] * rk) // S, (g2_0[1] * rk) // S)
        g2_err = cdiv(norm_upper(g2_0[0], g2_0[1]) * rk_err, S) + 2
        rem += cdiv(g2_err * r2_ub, S)
        d2_cc.append(g2)
        g3_0 = gadd((A1[k] * S, 0), gscale(A2[k], c2))
        g3 = ((g3_0[0] * rk) // S, (g3_0[1] * rk) // S)
        g3_err = cdiv(norm_upper(g3_0[0], g3_0[1]) * rk_err, S) + 2
        rem += cdiv(g3_err * r3_ub, S)
        d3_cc.append(g3)
        rem += cdiv(abs(A2[k]) * (rk + rk_err) * r2_ub * r3_ub, S * S)
    return cc, d2_cc, d3_cc, rem

def build_P2_int(c2, c3, R3, r2_ub, r3_ub, r2_min):
    z0, eta_ub = approx_inv_int(c2)
    z0_ub = norm_upper(z0[0], z0[1])
    xi_ub = eta_ub + cdiv(r2_ub * z0_ub, S)
    dz_max = cdiv(xi_ub * S, r2_min)
    dz_quad = cdiv(eta_ub * z0_ub, S) + cdiv(xi_ub * xi_ub, r2_min)
    zp = [fp_pow(z0, m) for m in range(7)]
    z0_sq, z0_sq_err = zp[2]
    dzp = [S]
    for j in range(1, 7):
        dzp.append(cdiv(dzp[-1] * dz_max, S))
    rp = [fp_real_pow(R3, k) for k in range(5)]
    c3_plus1 = gadd((S, 0), c3)
    c3_ub = norm_upper(c3[0], c3[1])
    c3p1_ub = norm_upper(c3_plus1[0], c3_plus1[1])
    z0_sq_ub = norm_upper(z0_sq[0], z0_sq[1])
    cc = []; d2_cc = []; d3_cc = []; rem = 0
    for k in range(5):
        rk, rk_err = rp[k]
        rk_ub = rk + rk_err
        t_val = []; t_err = []; b_val = []; b_err = []
        for j in range(k + 3):
            tv = (0, 0); te = 0
            if j <= k:
                zv, ze = zp[k - j]
                w = A0[k] * COMB[k][j]
                tv = gadd(tv, gscale(w, zv)); te += abs(w) * ze
            if j <= k + 1:
                zv, ze = zp[k + 1 - j]
                w = A1[k] * COMB[k + 1][j]
                p1 = fp_mul(c3_plus1, zv)
                tv = gadd(tv, gscale(w, p1))
                te += abs(w) * (cdiv(c3p1_ub * ze, S) + 2)
            if j <= k + 2:
                zv, ze = zp[k + 2 - j]
                w = A2[k] * COMB[k + 2][j]
                p2 = fp_mul(c3, zv)
                tv = gadd(tv, gscale(w, p2))
                te += abs(w) * (cdiv(c3_ub * ze, S) + 2)
            t_val.append(tv); t_err.append(te)
            bv = (0, 0); be = 0
            if j <= k + 1:
                zv, ze = zp[k + 1 - j]
                w = A1[k] * COMB[k + 1][j]
                bv = gadd(bv, gscale(w, zv)); be += abs(w) * ze
            if j <= k + 2:
                zv, ze = zp[k + 2 - j]
                w = A2[k] * COMB[k + 2][j]
                bv = gadd(bv, gscale(w, zv)); be += abs(w) * ze
            b_val.append(bv); b_err.append(be)
        ck = ((t_val[0][0] * rk) // S, (t_val[0][1] * rk) // S)
        rem += cdiv(t_err[0] * rk_ub + norm_upper(t_val[0][0], t_val[0][1]) * rk_err, S) + 2
        cc.append(ck)
        t1z2 = fp_mul(gscale(-1, t_val[1]), z0_sq)
        t1_ub = norm_upper(t_val[1][0], t_val[1][1])
        t1z2_err = cdiv(t_err[1] * z0_sq_ub + (t1_ub + t_err[1]) * z0_sq_err, S) + 2
        g2 = ((t1z2[0] * rk) // S, (t1z2[1] * rk) // S)
        g2_err = cdiv(t1z2_err * rk_ub + norm_upper(t1z2[0], t1z2[1]) * rk_err, S) + 2
        rem += cdiv(g2_err * r2_ub, S)
        d2_cc.append(g2)
        g3 = ((b_val[0][0] * rk) // S, (b_val[0][1] * rk) // S)
        g3_err = cdiv(b_err[0] * rk_ub + norm_upper(b_val[0][0], b_val[0][1]) * rk_err, S) + 2
        rem += cdiv(g3_err * r3_ub, S)
        d3_cc.append(g3)
        rem_k = cdiv((t1_ub + t_err[1]) * dz_quad, S)
        for j in range(2, k + 3):
            rem_k += cdiv((norm_upper(t_val[j][0], t_val[j][1]) + t_err[j]) * dzp[j], S)
        for j in range(1, k + 3):
            rem_k += cdiv((norm_upper(b_val[j][0], b_val[j][1]) + b_err[j]) * r3_ub * dzp[j], S * S)
        rem += cdiv(rem_k * rk_ub, S)
    return cc, d2_cc, d3_cc, rem

def check_two_var_exact_int(x2, y2, hx2, hy2, x3, y3, hx3, hy3, a1, a2, a3, gidx):
    c2 = (x2, y2); c3 = (x3, y3)
    mx3 = max(abs(x3 - hx3), abs(x3 + hx3)); my3 = max(abs(y3 - hy3), abs(y3 + hy3))
    R3 = min(S, norm_upper(mx3, my3))
    r2_ub = norm_upper(hx2, hy2); r3_ub = norm_upper(hx3, hy3)
    r2_min = rmin_lb_int(x2, y2, hx2, hy2); r3_min = rmin_lb_int(x3, y3, hx3, hy3)
    if (a2 != (0, 0) and r2_min < S // 3) or (a3 != (0, 0) and r3_min < S // 3):
        return False
    cc = [(0, 0)] * 5; d2_cc = [(0, 0)] * 5; d3_cc = [(0, 0)] * 5; rem = 0
    if a1 != (0, 0):
        c1, g2_1, g3_1, rem1 = build_P1_int(c2, c3, R3, r2_ub, r3_ub)
        a1_ub = norm_upper(a1[0], a1[1])
        for k in range(5):
            cc[k] = gadd(cc[k], gmul(a1, c1[k]))
            d2_cc[k] = gadd(d2_cc[k], gmul(a1, g2_1[k]))
            d3_cc[k] = gadd(d3_cc[k], gmul(a1, g3_1[k]))
        rem += a1_ub * rem1
    if a2 != (0, 0):
        c2p, g2_2, g3_2, rem2 = build_P2_int(c2, c3, R3, r2_ub, r3_ub, r2_min)
        a2_ub = norm_upper(a2[0], a2[1])
        for k in range(5):
            cc[k] = gadd(cc[k], gmul(a2, c2p[k]))
            d2_cc[k] = gadd(d2_cc[k], gmul(a2, g2_2[k]))
            d3_cc[k] = gadd(d3_cc[k], gmul(a2, g3_2[k]))
        rem += a2_ub * rem2
    if a3 != (0, 0):
        c3p, g3_3, g2_3, rem3 = build_P2_int(c3, c2, R3, r3_ub, r2_ub, r3_min)
        a3_ub = norm_upper(a3[0], a3[1])
        for k in range(5):
            cc[k] = gadd(cc[k], gmul(a3, c3p[k]))
            d2_cc[k] = gadd(d2_cc[k], gmul(a3, g2_3[k]))
            d3_cc[k] = gadd(d3_cc[k], gmul(a3, g3_3[k]))
        rem += a3_ub * rem3
    a_sum_S = norm_upper(a1[0] * S, a1[1] * S) + norm_upper(a2[0] * S, a2[1] * S) + norm_upper(a3[0] * S, a3[1] * S)
    return check_poly_circle_exact(cc, d2_cc, d3_cc, hx2, hy2, r2_ub, hx3, hy3, r3_ub, rem, 105 * a_sum_S, gidx)

def box_rmin_sq_int(x, y, hx, hy):
    mx = 0 if (x - hx <= 0 <= x + hx) else min(abs(x - hx), abs(x + hx))
    my = 0 if (y - hy <= 0 <= y + hy) else min(abs(y - hy), abs(y + hy))
    return mx * mx + my * my

def box_rmax_sq_int(x, y, hx, hy):
    mx = max(abs(x - hx), abs(x + hx)); my = max(abs(y - hy), abs(y + hy))
    return min(S * S, mx * mx + my * my)

def box_inside_Cplus_int(x, y, hx, hy):
    return (y - hy >= 442368 and x - hx >= -901120 and x + hx <= 933888 and
            (x + hx) - (y - hy) <= 409600 and -(x - hx) - (y - hy) <= 311296)

def box_outside_Cplus_int(x, y, hx, hy):
    return (y + hy < 442368 or x + hx < -901120 or x - hx > 933888 or
            (x - hx) - (y + hy) > 409600 or -(x + hx) - (y + hy) > 311296 or
            box_rmin_sq_int(x, y, hx, hy) > S * S)

def box_outside_Cminus_int(x, y, hx, hy):
    return box_outside_Cplus_int(x, -y, hx, hy)

# ---------------------------------------------------------------------------
# Recursive Tree Builders -> Lean AST strings
# ---------------------------------------------------------------------------
H8A = [420, -700, 700, -420, 140, -20]
H8B = [-140, 350, -420, 280, -100, 15]
B_cc = [(-140 * S, 0), (350 * S, 0), (-420 * S, 0), (280 * S, 0), (-100 * S, 0), (15 * S, 0)]
c0_dc = [280, -280, 168, -56, 8]; c1_dc = [-70, 112, -84, 32, -5]

def build_dc_tree(x, y, hx, hy):
    cc = [((c0_dc[k] * S + c1_dc[k] * x), c1_dc[k] * y) for k in range(5)]
    d2_cc = [(c1_dc[k] * S, 0) for k in range(5)]
    for g in [0, 1, 2, 3]:
        if check_poly_circle_exact(cc, d2_cc, [], hx, hy, norm_upper(hx, hy), 0, 0, 0, 0, 105 * S, g):
            return f"(.leaf {g})", 1
    if hx >= hy:
        nh = hx // 2
        l, nl = build_dc_tree(x - nh, y, nh, hy)
        r, nr = build_dc_tree(x + nh, y, nh, hy)
        return f"(.splitX {l} {r})", nl + nr
    else:
        nh = hy // 2
        l, nl = build_dc_tree(x, y - nh, hx, nh)
        r, nr = build_dc_tree(x, y + nh, hx, nh)
        return f"(.splitY {l} {r})", nl + nr

def build_s1c_tree(x, y, hx, hy, depth=0):
    if box_rmin_sq_int(x, y, hx, hy) > S * S:
        return ".outDisk", 0
    if box_inside_Cplus_int(x, y, hx, hy):
        return ".inCplus", 0
    mdx = max(abs(x - hx - S), abs(x + hx - S)); mdy = max(abs(y - hy), abs(y + hy))
    if 400 * (mdx * mdx + mdy * mdy) <= S * S:
        return ".inBall", 0
    cc = [(H8A[k] * S + H8B[k] * x, H8B[k] * y) for k in range(6)]
    r2_ub = norm_upper(hx, hy)
    for g in [0, 1, 2, 3, 4]:
        if check_poly_circle_exact(cc, B_cc, [], hx, hy, r2_ub, 0, 0, 0, 0, 105 * S, g):
            return f"(.leaf {g})", 1
    assert depth <= 22, f"Stage 1c failed at {x, y, hx, hy}"
    if hx >= hy:
        nh = hx // 2
        l, nl = build_s1c_tree(x - nh, y, nh, hy, depth + 1)
        r, nr = build_s1c_tree(x + nh, y, nh, hy, depth + 1)
        return f"(.splitX {l} {r})", nl + nr
    else:
        nh = hy // 2
        l, nl = build_s1c_tree(x, y - nh, hx, nh, depth + 1)
        r, nr = build_s1c_tree(x, y + nh, hx, nh, depth + 1)
        return f"(.splitY {l} {r})", nl + nr

U32 = np.array([complex(a / c, b / c) for (a, b, c, _) in INT_GRIDS[1]])
def fast_eval_v(c2, c3, R3):
    s = c2 + c3; p = c2 * c3
    c1 = [(A0[k] + A1[k] * s + A2[k] * p) * (R3 ** k) for k in range(5)]
    z2 = 1.0 / c2; s2 = z2 + c3 * z2; p2 = c3 * z2 * z2; r2 = R3 * z2
    c2p = [(A0[k] + A1[k] * s2 + A2[k] * p2) * (r2 ** k) for k in range(5)]
    z3 = 1.0 / c3; s3 = z3 + c2 * z3; p3 = c2 * z3 * z3; r3 = R3 * z3
    c3p = [(A0[k] + A1[k] * s3 + A2[k] * p3) * (r3 ** k) for k in range(5)]
    v1 = sum(c1[k] * U32 ** k for k in range(5))
    v2 = sum(c2p[k] * U32 ** k for k in range(5))
    v3 = sum(c3p[k] * U32 ** k for k in range(5))
    return v1, v2, v3

def suggest_candidates(x2, y2, hx2, hy2, x3, y3, hx3, hy3):
    c2 = complex(x2 / S, y2 / S); c3 = complex(x3 / S, y3 / S)
    R3 = min(1.0, math.hypot(max(abs(x3 - hx3), abs(x3 + hx3)) / S, max(abs(y3 - hy3), abs(y3 + hy3)) / S))
    v1, v2, v3 = fast_eval_v(c2, c3, R3)
    m1 = float(np.min(np.abs(v1))) / 105.0
    m2 = float(np.min(np.abs(v2))) / 105.0
    m3 = float(np.min(np.abs(v3))) / 105.0
    cands = []
    for m, wts in sorted([(m1, ((8, 0), (0, 0), (0, 0))), (m2, ((0, 0), (8, 0), (0, 0))), (m3, ((0, 0), (0, 0), (8, 0)))], reverse=True):
        if m > 1.001: cands.append((m, wts))
    for va, vb, mk in [(v1, v2, lambda l: ((8, 0), l, (0, 0))),
                       (v1, v3, lambda l: ((8, 0), (0, 0), l)),
                       (v2, v3, lambda l: ((0, 0), (8, 0), l))]:
        i_min = int(np.argmin(np.abs(va)))
        if abs(vb[i_min]) > 1e-6:
            dir_l = va[i_min] / vb[i_min]; dir_l /= abs(dir_l)
            bm = 0.0; bw = None
            for scale in [0.5, 1.0, 0.25, 0.75]:
                lr = int(round(scale * dir_l.real * 8)); li = int(round(scale * dir_l.imag * 8))
                if lr == 0 and li == 0: continue
                lam = complex(lr / 8.0, li / 8.0)
                mp = float(np.min(np.abs(va + lam * vb))) / (105.0 * (1.0 + abs(lam)))
                if mp > bm: bm = mp; bw = mk((lr, li))
            if bm > 1.001: cands.append((bm, bw))
    cands.sort(key=lambda t: t[0], reverse=True)
    return cands[:4]

def build_twovar_tree(x2, y2, hx2, hy2, x3, y3, hx3, hy3, neg_y3, depth=0):
    if box_outside_Cplus_int(x2, y2, hx2, hy2):
        return ".outC2", 0
    if (box_outside_Cminus_int if neg_y3 else box_outside_Cplus_int)(x3, y3, hx3, hy3):
        return ".outC3", 0
    if box_rmin_sq_int(x3, y3, hx3, hy3) > box_rmax_sq_int(x2, y2, hx2, hy2):
        return ".ordCut", 0
    if 40000 * box_rmax_sq_int(x2, y2, hx2, hy2) <= 33489 * S * S:
        return ".r1bCut", 0
    if neg_y3:
        for g in [0, 1, 2, 3]:
            if check_two_var_exact_int(x2, y2, hx2, hy2, x3, y3, hx3, hy3, (8, 0), (0, 0), (0, 0), g):
                return f"(.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨0,0⟩ {g})", 1
    else:
        if max(hx2, hy2, hx3, hy3) <= S // 2:
            for (est_m, (a1, a2, a3)) in suggest_candidates(x2, y2, hx2, hy2, x3, y3, hx3, hy3):
                g_list = [0, 1, 2] if est_m > 1.06 else ([1, 2, 3] if est_m > 1.02 else [2, 3, 4])
                for g in g_list:
                    if check_two_var_exact_int(x2, y2, hx2, hy2, x3, y3, hx3, hy3, a1, a2, a3, g):
                        return f"(.leaf ⟨{a1[0]},{a1[1]}⟩ ⟨{a2[0]},{a2[1]}⟩ ⟨{a3[0]},{a3[1]}⟩ {g})", 1
    assert depth <= 26, f"TwoVar failed at {x2, y2, hx2, hy2, x3, y3, hx3, hy3}"
    axis = int(np.argmax([hx2, hy2, hx3, hy3]))
    if axis == 0:
        nh = hx2 // 2
        l, nl = build_twovar_tree(x2 - nh, y2, nh, hy2, x3, y3, hx3, hy3, neg_y3, depth + 1)
        r, nr = build_twovar_tree(x2 + nh, y2, nh, hy2, x3, y3, hx3, hy3, neg_y3, depth + 1)
        return f"(.splitX2 {l} {r})", nl + nr
    elif axis == 1:
        nh = hy2 // 2
        l, nl = build_twovar_tree(x2, y2 - nh, hx2, nh, x3, y3, hx3, hy3, neg_y3, depth + 1)
        r, nr = build_twovar_tree(x2, y2 + nh, hx2, nh, x3, y3, hx3, hy3, neg_y3, depth + 1)
        return f"(.splitY2 {l} {r})", nl + nr
    elif axis == 2:
        nh = hx3 // 2
        l, nl = build_twovar_tree(x2, y2, hx2, hy2, x3 - nh, y3, nh, hy3, neg_y3, depth + 1)
        r, nr = build_twovar_tree(x2, y2, hx2, hy2, x3 + nh, y3, nh, hy3, neg_y3, depth + 1)
        return f"(.splitX3 {l} {r})", nl + nr
    else:
        nh = hy3 // 2
        l, nl = build_twovar_tree(x2, y2, hx2, hy2, x3, y3 - nh, hx3, nh, neg_y3, depth + 1)
        r, nr = build_twovar_tree(x2, y2, hx2, hy2, x3, y3 + nh, hx3, nh, neg_y3, depth + 1)
        return f"(.splitY3 {l} {r})", nl + nr

def emit_stage1_and_stage2():
    t0 = time.time()
    dc_tree, dc_n = build_dc_tree(16384, 745472, 917504, 303104)
    s1c_tree, s1c_n = build_s1c_tree(0, S // 2, S, S // 2)
    print(f"Stage 1 built: DoubleCrit={dc_n} leaves, Stage1c={s1c_n} leaves ({time.time()-t0:.2f}s)", flush=True)
    p1 = os.path.join(LEAN_DIR, "Stage1Certs.lean")
    with open(p1, "w") as f:
        f.write("\n".join([
            "import DualSmale.CertWrappers",
            "",
            "namespace DualSmale",
            "",
            "theorem stage0Box_cert : checkStage0Box = true := by decide",
            "theorem stage0A1_cert : checkStage0A1 = true := by decide",
            "theorem stage1b_cert : checkStage1b = true := by decide",
            "",
            f"def doubleCritTree : Box2DTree := {dc_tree}",
            "theorem doubleCrit_cert : checkDoubleCritTree 16384 745472 917504 303104 doubleCritTree = true := by decide",
            "",
            f"def stage1cTree : Stage1cTree := {s1c_tree}",
            f"theorem stage1c_cert : checkStage1cTree 0 {S//2} {S} {S//2} stage1cTree = true := by decide",
            "",
            "end DualSmale",
            "",
        ]))
    print(f"Wrote {p1}")

    t1 = time.time()
    s2_tree, s2_n = build_twovar_tree(16384, 745472, 917504, 303104, 16384, -745472, 917504, 303104, True)
    print(f"Stage 2 built: {s2_n} poly leaves ({time.time()-t1:.2f}s)", flush=True)
    p2 = os.path.join(LEAN_DIR, "Stage2Cert.lean")
    with open(p2, "w") as f:
        f.write("\n".join([
            "import DualSmale.CertWrappers",
            "",
            "namespace DualSmale",
            "",
            f"def stage2Tree : TwoVarTree := {s2_tree}",
            "theorem stage2_cert : checkTwoVarTree 16384 745472 917504 303104 16384 (-745472) 917504 303104 true stage2Tree = true := by decide",
            "",
            "end DualSmale",
            "",
        ]))
    print(f"Wrote {p2}")

def emit_stage3_shards():
    # Split root box (16384, 745472, 917504, 303104)^2 to depth 4 -> 16 shards!
    # Order of splits: X2, X3, X2, X3 (or Y2, Y3) -> let's split X2, Y2, X3, Y3 (16 equal geometric shards)!
    x0, y0, hx0, hy0 = 16384, 745472, 917504, 303104
    t0 = time.time()
    tot_leaves = 0
    idx = 0
    for ix2 in range(2):
        nx2 = x0 + (-1 if ix2 == 0 else 1) * (hx0 // 2)
        for iy2 in range(2):
            ny2 = y0 + (-1 if iy2 == 0 else 1) * (hy0 // 2)
            for ix3 in range(2):
                nx3 = x0 + (-1 if ix3 == 0 else 1) * (hx0 // 2)
                for iy3 in range(2):
                    ny3 = y0 + (-1 if iy3 == 0 else 1) * (hy0 // 2)
                    ts = time.time()
                    tree, n = build_twovar_tree(nx2, ny2, hx0 // 2, hy0 // 2, nx3, ny3, hx0 // 2, hy0 // 2, False)
                    tot_leaves += n
                    ps = os.path.join(LEAN_DIR, f"Stage3Cert{idx}.lean")
                    with open(ps, "w") as f:
                        f.write("\n".join([
                            "import DualSmale.CertWrappers",
                            "",
                            "namespace DualSmale",
                            "",
                            f"def stage3Tree{idx} : TwoVarTree := {tree}",
                            f"theorem stage3_cert_{idx} : checkTwoVarTree ({nx2}) ({ny2}) ({hx0//2}) ({hy0//2}) ({nx3}) ({ny3}) ({hx0//2}) ({hy0//2}) false stage3Tree{idx} = true := by decide",
                            "",
                            "end DualSmale",
                            "",
                        ]))
                    print(f"  Shard {idx:2d}: {n:4d} poly leaves ({time.time()-ts:.2f}s) -> {os.path.basename(ps)}", flush=True)
                    idx += 1
    print(f"Stage 3 COMPLETE: {tot_leaves} total poly leaves across 16 shards ({time.time()-t0:.1f}s)", flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--grids-only", action="store_true")
    ap.add_argument("--all", action="store_true")
    args = ap.parse_args()
    emit_grids_lean()
    if args.all:
        emit_stage1_and_stage2()
        emit_stage3_shards()
