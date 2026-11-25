//! Exact-integer-coefficient, 100% outward-rounded interval bounds for Dual Smale MVC at n = 8.
//!
//! Every polynomial in this module is evaluated directly from the exact integer coefficients
//!   105 * 8 * (-1)^m / ((m + 1)(m + 2)) = [420, -140, 70, -42, 28, -20, 15]
//! with zero quadrature approximations and strict IEEE-754 outward rounding throughout.

use crate::interval::{down, up, CIv, Iv, PBox};

pub const COEFF_105: [f64; 7] = [420.0, -140.0, 70.0, -42.0, 28.0, -20.0, 15.0];
pub const THRESH_105: f64 = 105.0;
/// 105 * 8 * G_8(w) = sum_{m=0}^6 COEFF_105[m] * binom(6, m) * w^m
pub const G8_105: [f64; 7] = [420.0, -840.0, 1050.0, -840.0, 420.0, -120.0, 15.0];
/// Exact binomial table for n <= 6
pub const BINOM: [[f64; 7]; 7] = [
    [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 2.0, 1.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 3.0, 3.0, 1.0, 0.0, 0.0, 0.0],
    [1.0, 4.0, 6.0, 4.0, 1.0, 0.0, 0.0],
    [1.0, 5.0, 10.0, 10.0, 5.0, 1.0, 0.0],
    [1.0, 6.0, 15.0, 20.0, 15.0, 6.0, 1.0],
];

/// Rigorous linearized lower bound on a scaled complex functional `F(w)` (threshold `105.0`):
/// For EVERY `w` in the 6 polar boxes (`w_k = c_k + rot_k * (du_k + i dv_k)`, `|du_k| <= hu_k`, `|dv_k| <= hv_k`),
///   `105 * |F(w)| >= Re(dir * 105 * F(w)) >= c0_lo + sum_k (gu_k * du_k + gv_k * dv_k) - hi_hi`
/// where `gu_k in [gu[k].lo, gu[k].hi]` and `gv_k in [gv[k].lo, gv[k].hi]`.
#[derive(Clone, Copy)]
pub struct RigLinBound {
    pub c0_lo: f64,     // rigorous lower bound on |F(c)| * 105
    pub c0_mid: f64,    // approximate |F(c)| (divided by 105, heuristic only)
    pub gu: [Iv; 6],    // rigorous enclosure of linear du_k coefficient (scaled by 105)
    pub gv: [Iv; 6],    // rigorous enclosure of linear dv_k coefficient (scaled by 105)
    pub hi_hi: f64,     // rigorous upper bound on higher-order remainder (scaled by 105)
    pub lb_105: f64,    // rigorous lower bound on 105 * |F(w)| over the entire 6-box product
}

/// Choose a safe exact `f64` unit-or-sub-unit complex direction `dir` with `|dir| <= 1` RIGOROUSLY!
/// For ANY complex number `z` and any `dir` with `|dir| <= 1`: `|z| >= Re(dir * z)`.
/// We pick `dir` close to `conj(c0) / |c0|` and rigorously scale down if `|dir|_hi > 1`.
#[inline]
fn safe_unit_dir(c0: CIv) -> (f64, f64) {
    let mx = 0.5 * (c0.re.lo + c0.re.hi);
    let my = 0.5 * (c0.im.lo + c0.im.hi);
    let norm = mx.hypot(my);
    if norm <= 1e-12 {
        return (1.0, 0.0);
    }
    // Scale slightly down by (1 - 1e-12) so |dir|^2 <= 1 is trivially certified with outward rounding!
    let s = (1.0 - 1e-12) / norm;
    let dx = mx * s;
    let dy = -my * s;
    let norm_sq_hi = Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).hi;
    if norm_sq_hi <= 1.0 {
        (dx, dy)
    } else {
        // Fallback: divide by strict upper bound on norm
        let n_hi = Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).sqrt().hi;
        let dx2 = down(dx / n_hi).min(dx / n_hi);
        let dy2 = down(dy / n_hi).min(dy / n_hi);
        if Iv::pt(dx2).sqr().add(Iv::pt(dy2).sqr()).hi <= 1.0 {
            (dx2, dy2)
        } else {
            (1.0, 0.0)
        }
    }
}

/// Rigorous outward-rounded exact-integer directional Taylor lower bound for `105 * 8 * P(1)`.
pub fn eval_p1_rigorous(boxes: &[PBox; 6]) -> RigLinBound {
    // Fold w_k = c_k + d_k backwards into COEFF_105 using outward-rounded CIv!
    let mut cur = [[CIv::zero(); 7]; 64];
    for d in 0..7 {
        cur[0][d] = CIv::pt(COEFF_105[d], 0.0);
    }
    let mut sz = 1usize;
    for k in 0..6 {
        let ck = CIv::pt(boxes[k].c.0, boxes[k].c.1);
        let max_d = 6 - k;
        for m in (0..sz).rev() {
            for d in 0..max_d {
                let v0 = cur[m][d];
                let v1 = cur[m][d + 1];
                cur[m][d] = v0.add(ck.mul(v1));
                cur[m | sz][d] = v1;
            }
        }
        sz <<= 1;
    }

    let c0_civ = cur[0][0];
    let dir_pt = safe_unit_dir(c0_civ);
    let dir = CIv::pt(dir_pt.0, dir_pt.1);

    // Since |dir| <= 1 rigorously, |P(w)| >= Re(dir * P(w))!
    // Center contribution: Re(dir * cur[0][0]).lo
    let c0_lo = dir.mul(c0_civ).re.lo;
    let c0_mid = 0.5 * (c0_civ.abs().lo + c0_civ.abs().hi) / THRESH_105;

    // Linear terms: Re(dir * cur[1<<k][0] * rot_k * (du_k + i dv_k))
    //             = (dir * cur[1<<k][0] * rot_k).re * du_k - (dir * cur[1<<k][0] * rot_k).im * dv_k
    let mut gu = [Iv::pt(0.0); 6];
    let mut gv = [Iv::pt(0.0); 6];
    let mut lin_err_hi = 0.0f64;
    for k in 0..6 {
        let rot_k = CIv::pt(boxes[k].rot.0, boxes[k].rot.1);
        let ck = dir.mul(cur[1 << k][0]).mul(rot_k);
        gu[k] = ck.re;
        gv[k] = ck.im.neg();
        let term_u = up(gu[k].abs_max() * boxes[k].hu);
        let term_v = up(gv[k].abs_max() * boxes[k].hv);
        lin_err_hi = up(lin_err_hi + up(term_u + term_v));
    }

    // Higher-order terms (|m| >= 2): bounded by |cur[m][0]|_hi * prod_{k in m} rad_k
    let mut rprod_hi = [1.0f64; 64];
    for m in 1..64usize {
        let lsb = m & (!m + 1);
        let k = lsb.trailing_zeros() as usize;
        rprod_hi[m] = up(rprod_hi[m ^ lsb] * boxes[k].rad);
    }
    let mut hi_hi = 0.0f64;
    for m in 1..64usize {
        if m.count_ones() >= 2 {
            let term = up(cur[m][0].abs().hi * rprod_hi[m]);
            hi_hi = up(hi_hi + term);
        }
    }
    let lb_105 = down(down(c0_lo - lin_err_hi) - hi_hi);
    RigLinBound { c0_lo, c0_mid, gu, gv, hi_hi, lb_105 }
}

/// Shift a degree-6 complex polynomial `sum_{p=0}^6 a[p] * w^p` around exact point `c`
/// so `sum_{p=0}^6 a[p] * (c + d)^p = sum_{q=0}^6 out[q] * d^q`, with strict outward rounding.
#[inline]
fn shift_poly6(a: &[f64; 7], c: CIv) -> [CIv; 7] {
    let mut p = [CIv::zero(); 7];
    for k in 0..7 {
        p[k] = CIv::pt(a[k], 0.0);
    }
    let mut out = [CIv::zero(); 7];
    for j in 0..7 {
        let mut val = p[6 - j];
        let mut next = [CIv::zero(); 7];
        next[6 - j] = val;
        for k in (0..(6 - j)).rev() {
            val = val.mul(c).add(p[k]);
            next[k] = val;
        }
        out[j] = val;
        for k in 0..(6 - j) {
            p[k] = next[k + 1];
        }
    }
    out
}

/// Exact integer polynomial coefficients of A_r(w_j) = COEFF_105[r] * w_j^{6-r} + COEFF_105[r+1] * w_j^{5-r}
/// for r = 0..5, where 105 * Q_j(w) = sum_{r=0}^5 e_r(w_{-j}) * A_r(w_j)!
const A_POLY_105: [[f64; 7]; 6] = [
    [0.0, 0.0, 0.0, 0.0, 0.0, -140.0, 420.0], // r=0: 420 w^6 - 140 w^5
    [0.0, 0.0, 0.0, 0.0, 70.0, -140.0, 0.0],  // r=1: -140 w^5 + 70 w^4
    [0.0, 0.0, 0.0, -42.0, 70.0, 0.0, 0.0],   // r=2: 70 w^4 - 42 w^3
    [0.0, 0.0, 28.0, -42.0, 0.0, 0.0, 0.0],   // r=3: -42 w^3 + 28 w^2
    [0.0, -20.0, 28.0, 0.0, 0.0, 0.0, 0.0],   // r=4: 28 w^2 - 20 w
    [15.0, -20.0, 0.0, 0.0, 0.0, 0.0, 0.0],   // r=5: -20 w + 15
];

/// Rigorous outward-rounded exact-integer directional Taylor lower bound for
/// `105 * 8 * P(zeta_{j+2}) / zeta_{j+2} = 105 * Q_j(w) / w_j^6`.
///
/// Exact algebraic identity (ZERO quadrature floats!):
///   105 * Q_j(w) / w_j^6 = gamma + Delta_j(w) / w_j^6
/// where `gamma` is an EXACT `f64` complex constant chosen near `105 * Q_j(c) / c_j^6`,
/// and `Delta_j(w) = 105 * Q_j(w) - gamma * w_j^6`!
/// Then splitting `Delta_j(w) = Delta_0 + Delta_1(d) + Delta_{>=2}(d)`:
///   105 * Q_j(w) / w_j^6 = gamma + Delta_1(d) / c_j^6
///                        + Delta_0 / w_j^6
///                        + Delta_1(d) * (1/w_j^6 - 1/c_j^6)
///                        + Delta_{>=2}(d) / w_j^6 !
pub fn eval_qj_rigorous(j: usize, boxes: &[PBox; 6]) -> RigLinBound {
    let bj = boxes[j];
    let cj = CIv::pt(bj.c.0, bj.c.1);
    let rj = bj.rad;
    let abs_cj_iv = cj.abs();
    let min_wj = bj.r0; // Exact minimum modulus on polar box!
    if min_wj <= 1e-6 {
        return RigLinBound {
            c0_lo: -1e9, c0_mid: 0.0, gu: [Iv::pt(0.0); 6], gv: [Iv::pt(0.0); 6], hi_hi: 1e9, lb_105: -1e9,
        };
    }

    let mut oc = [CIv::zero(); 5];
    let mut or = [0.0f64; 5];
    let mut oidx = [0usize; 5];
    let mut p = 0;
    for k in 0..6 {
        if k != j {
            oc[p] = CIv::pt(boxes[k].c.0, boxes[k].c.1);
            or[p] = boxes[k].rad;
            oidx[p] = k;
            p += 1;
        }
    }

    // Step 1: Shift each A_r(w_j) around cj -> a_shifted[r][deg_dj]
    // Then fold the 5 other variables w_k = oc[k] + d_k backwards!
    // State: cur[mask][r][deg_dj], mask in 0..32, r in 0..6, deg_dj in 0..7!
    // Wait: at step k=0..4, max_r = 5 - k, so total inner ops is tiny (~60 * 7 = 420 CIv muls!).
    let mut cur = [[[CIv::zero(); 7]; 6]; 32];
    for r in 0..6 {
        cur[0][r] = shift_poly6(&A_POLY_105[r], cj);
    }
    let mut sz = 1usize;
    for k in 0..5 {
        let ck = oc[k];
        let max_r = 5 - k;
        for m in (0..sz).rev() {
            for r in 0..max_r {
                let deg_lim = 6 - r; // degree of A_r is 6 - r (wait: shifted preserves degree <= 6 - r!)
                for d in 0..=deg_lim {
                    let v0 = cur[m][r][d];
                    let v1 = if d <= 5 - r { cur[m][r + 1][d] } else { CIv::zero() };
                    cur[m][r][d] = v0.add(ck.mul(v1));
                    cur[m | sz][r][d] = v1;
                }
            }
        }
        sz <<= 1;
    }
    // Now total(mask, deg_dj) = cur[mask][0][deg_dj] for mask in 0..32, deg_dj in 0..7!

    let cj6 = cj.powi(6);
    let gamma_civ = cur[0][0][0].div(cj6);
    // Pick EXACT f64 constant gamma_pt = midpoint of gamma_civ!
    let gx = 0.5 * (gamma_civ.re.lo + gamma_civ.re.hi);
    let gy = 0.5 * (gamma_civ.im.lo + gamma_civ.im.hi);
    let gamma = CIv::pt(gx, gy);

    // Subtract gamma * (cj + dj)^6 from mask = 0 entries!
    // (cj + dj)^6 = sum_{d=0}^6 binom(6, d) cj^{6-d} dj^d
    let mut cj_pows = [CIv::pt(1.0, 0.0); 7];
    for d in 1..7 {
        cj_pows[d] = cj_pows[d - 1].mul(cj);
    }
    for d in 0..7 {
        let term = gamma.mul(cj_pows[6 - d]).scale(BINOM[6][d]);
        cur[0][0][d] = cur[0][0][d].sub(term);
    }
    // Note: cur[0][0][0] is Delta_0 (tiny ~1e-13 enclosure of 0)!

    let dir_pt = safe_unit_dir(gamma);
    let dir = CIv::pt(dir_pt.0, dir_pt.1);
    let c0_lo = dir.mul(gamma).re.lo;
    let c0_mid = gx.hypot(gy) / THRESH_105;

    // Linear terms of Delta_1(d) / cj^6 projected by dir:
    let mut gu = [Iv::pt(0.0); 6];
    let mut gv = [Iv::pt(0.0); 6];
    let mut lin_err_hi = 0.0f64;
    let mut lin_abs_sum_hi = 0.0f64;

    // d_j linear term: cur[0][0][1]
    {
        let coeff = cur[0][0][1];
        let rot_j = CIv::pt(bj.rot.0, bj.rot.1);
        let c_lin = dir.mul(coeff.div(cj6)).mul(rot_j);
        gu[j] = c_lin.re;
        gv[j] = c_lin.im.neg();
        lin_err_hi = up(lin_err_hi + up(up(gu[j].abs_max() * bj.hu) + up(gv[j].abs_max() * bj.hv)));
        lin_abs_sum_hi = up(lin_abs_sum_hi + up(coeff.abs().hi * rj));
    }
    for k in 0..5 {
        let coeff = cur[1 << k][0][0];
        let bk = boxes[oidx[k]];
        let rot_k = CIv::pt(bk.rot.0, bk.rot.1);
        let c_lin = dir.mul(coeff.div(cj6)).mul(rot_k);
        gu[oidx[k]] = c_lin.re;
        gv[oidx[k]] = c_lin.im.neg();
        lin_err_hi = up(lin_err_hi + up(up(gu[oidx[k]].abs_max() * bk.hu) + up(gv[oidx[k]].abs_max() * bk.hv)));
        lin_abs_sum_hi = up(lin_abs_sum_hi + up(coeff.abs().hi * or[k]));
    }

    // Rigorous lower bound on |w_j|^6 >= min_wj^6
    let denom_lo = Iv::pt(min_wj).powi_nonneg(6).lo;
    let abs_cj_hi = abs_cj_iv.hi;
    let abs_cj_lo = abs_cj_iv.lo;
    let abs_cj6_lo = Iv::pt(abs_cj_lo).powi_nonneg(6).lo;

    // Rigorous upper bound on |(c_j + d_j)^6 - c_j^6| <= (|c_j|_hi + rj)^6 - |c_j|_hi^6
    // Check: sum_{d=1}^6 binom(6, d) |c_j|^{6-d} rj^d <= sum_{d=1}^6 binom(6, d) |c_j|_hi^{6-d} rj^d!
    let mut diff_c6_hi = 0.0f64;
    let mut cj_hi_pows = [1.0f64; 7];
    let mut rj_pows = [1.0f64; 7];
    for d in 1..7 {
        cj_hi_pows[d] = up(cj_hi_pows[d - 1] * abs_cj_hi);
        rj_pows[d] = up(rj_pows[d - 1] * rj);
    }
    for d in 1..7 {
        let term = up(up(BINOM[6][d] * cj_hi_pows[6 - d]) * rj_pows[d]);
        diff_c6_hi = up(diff_c6_hi + term);
    }
    let inv_diff_hi = up(diff_c6_hi / down(abs_cj6_lo * denom_lo));
    let cross_err_hi = up(lin_abs_sum_hi * inv_diff_hi);

    // Zero-th order residual |Delta_0| / denom_lo + higher-order terms |Delta_{>=2}| / denom_lo
    let mut rmask_hi = [1.0f64; 32];
    for m in 1..32usize {
        let lsb = m & (!m + 1);
        let k = lsb.trailing_zeros() as usize;
        rmask_hi[m] = up(rmask_hi[m ^ lsb] * or[k]);
    }
    let mut hi_num = cur[0][0][0].abs().hi; // Delta_0 residual!
    for m in 0..32usize {
        let mc = m.count_ones() as usize;
        for d in 0..7usize {
            if mc + d >= 2 {
                let term = up(up(cur[m][0][d].abs().hi * rmask_hi[m]) * rj_pows[d]);
                hi_num = up(hi_num + term);
            }
        }
    }
    let hi_hi = up(cross_err_hi + up(hi_num / denom_lo));
    let lb_105 = down(down(c0_lo - lin_err_hi) - hi_hi);
    RigLinBound { c0_lo, c0_mid, gu, gv, hi_hi, lb_105 }
}

/// Rigorous outward-rounded convex combination of two `RigLinBound`s with exact dyadic weight `a` in (0, 1):
///   `b = 1 - a`, returns rigorous lower bound on `105 * ((1 - a) * |F1| + a * |F2|) <= 105 * max(|F1|, |F2|)`.
#[inline]
pub fn combo_lb_rigorous(a: f64, l1: &RigLinBound, l2: &RigLinBound, boxes: &[PBox; 6]) -> f64 {
    let b = 1.0 - a; // Exact for dyadic a = 0.25, 0.5, 0.75!
    let c0_lo = down(down(b * l1.c0_lo) + down(a * l2.c0_lo));
    let hi_hi = up(up(b * l1.hi_hi) + up(a * l2.hi_hi));
    let mut lin_hi = 0.0f64;
    for k in 0..6 {
        let gu_comb = l1.gu[k].scale(b).add(l2.gu[k].scale(a));
        let gv_comb = l1.gv[k].scale(b).add(l2.gv[k].scale(a));
        let tu = up(gu_comb.abs_max() * boxes[k].hu);
        let tv = up(gv_comb.abs_max() * boxes[k].hv);
        lin_hi = up(lin_hi + up(tu + tv));
    }
    down(down(c0_lo - lin_hi) - hi_hi)
}

/// Rigorous outward-rounded equal average of `cnt >= 2` active `RigLinBound`s.
pub fn avg_lb_rigorous(list: &[RigLinBound], boxes: &[PBox; 6]) -> f64 {
    let cnt = list.len();
    if cnt < 2 {
        return -1e9;
    }
    let inv = Iv::pt(1.0).div(Iv::pt(cnt as f64));
    let mut c0_sum = 0.0f64;
    let mut hi_sum = 0.0f64;
    let mut gu_sum = [Iv::pt(0.0); 6];
    let mut gv_sum = [Iv::pt(0.0); 6];
    for l in list {
        c0_sum = down(c0_sum + l.c0_lo);
        hi_sum = up(hi_sum + l.hi_hi);
        for k in 0..6 {
            gu_sum[k] = gu_sum[k].add(l.gu[k]);
            gv_sum[k] = gv_sum[k].add(l.gv[k]);
        }
    }
    let c0_lo = down(c0_sum * inv.lo);
    let hi_hi = up(hi_sum * inv.hi);
    let mut lin_hi = 0.0f64;
    for k in 0..6 {
        let gu_avg = gu_sum[k].mul(inv);
        let gv_avg = gv_sum[k].mul(inv);
        let tu = up(gu_avg.abs_max() * boxes[k].hu);
        let tv = up(gv_avg.abs_max() * boxes[k].hv);
        lin_hi = up(lin_hi + up(tu + tv));
    }
    down(down(c0_lo - lin_hi) - hi_hi)
}

/// Rigorous evaluation of `105 * 8 * G_8(w)` on a complex interval `w` via Horner's method.
pub fn eval_g8_105(w: CIv) -> CIv {
    let mut acc = CIv::pt(G8_105[6], 0.0);
    for k in (0..6).rev() {
        acc = acc.mul(w).add(CIv::pt(G8_105[k], 0.0));
    }
    acc
}

/// Rigorous exact-integer centered-form lower bound on `105 * 8 * |H_8(a, v)|`
/// for `a` in polar/Cartesian box `a_box` and `v` in Cartesian box `v_civ`!
/// Exact formula:
///   105 * 8 * H_8(a, v) = A(v) + a * B(v)
/// where:
///   A(v) = sum_{q=0}^5 COEFF_105[q] * binom(5, q) * v^q
///        = 420 - 700 v + 700 v^2 - 420 v^3 + 140 v^4 - 20 v^5
///   B(v) = sum_{q=0}^5 COEFF_105[q+1] * binom(5, q) * v^q
///        = -140 + 350 v - 420 v^2 + 280 v^3 - 100 v^4 + 15 v^5 !
const H8_A: [f64; 6] = [420.0, -700.0, 700.0, -420.0, 140.0, -20.0];
const H8_B: [f64; 6] = [-140.0, 350.0, -420.0, 280.0, -100.0, 15.0];

pub fn eval_h8_105_lb(a_civ: CIv, v_civ: CIv) -> f64 {
    // Use centered Taylor form around midpoint (ac, vc) for super-tight enclosure!
    let ac = CIv::pt(0.5 * (a_civ.re.lo + a_civ.re.hi), 0.5 * (a_civ.im.lo + a_civ.im.hi));
    let vc = CIv::pt(0.5 * (v_civ.re.lo + v_civ.re.hi), 0.5 * (v_civ.im.lo + v_civ.im.hi));
    let da = a_civ.sub(ac);
    let dv = v_civ.sub(vc);

    // Direct Horner for A(v), A'(v), B(v), B'(v) on full v_civ (mean value form!)
    // Exact: H(a, v) = H(ac, vc) + B(vc) * da + (A'(v) + a * B'(v)) * dv + (B(v) - B(vc)) * da
    // Simpler exact mean-value form on (a_civ, v_civ):
    //   H(a, v) in H(ac, vc) + dH/da(a_civ, v_civ) * da + dH/dv(a_civ, v_civ) * dv !
    let eval_poly5 = |c: &[f64; 6], z: CIv| -> CIv {
        let mut acc = CIv::pt(c[5], 0.0);
        for k in (0..5).rev() { acc = acc.mul(z).add(CIv::pt(c[k], 0.0)); }
        acc
    };
    let eval_dpoly5 = |c: &[f64; 6], z: CIv| -> CIv {
        let mut acc = CIv::pt(5.0 * c[5], 0.0);
        for k in (1..5).rev() { acc = acc.mul(z).add(CIv::pt((k as f64) * c[k], 0.0)); }
        acc
    };

    let h_mid = eval_poly5(&H8_A, vc).add(ac.mul(eval_poly5(&H8_B, vc)));
    let dh_da = eval_poly5(&H8_B, v_civ);
    let dh_dv = eval_dpoly5(&H8_A, v_civ).add(a_civ.mul(eval_dpoly5(&H8_B, v_civ)));
    let h_encl = h_mid.add(dh_da.mul(da)).add(dh_dv.mul(dv));
    h_encl.abs().lo
}

/// Rigorous exact-integer mean-value-form lower bound on two-block GWS polynomial:
///   F_k(v1, v2) = 105 * 8 * int_0^1 (1-u) (1 - u v1)^k (1 - u v2)^{6-k} du
///               = sum_{p=0}^k sum_{q=0}^{6-k} binom(k, p) binom(6-k, q) COEFF_105[p+q] v1^p v2^q !
pub fn eval_twoblock_105_lb(k: usize, v1: CIv, v2: CIv) -> f64 {
    let k2 = 6 - k;
    let c1 = CIv::pt(0.5 * (v1.re.lo + v1.re.hi), 0.5 * (v1.im.lo + v1.im.hi));
    let c2 = CIv::pt(0.5 * (v2.re.lo + v2.re.hi), 0.5 * (v2.im.lo + v2.im.hi));
    let d1 = v1.sub(c1);
    let d2 = v2.sub(c2);

    let mut c1p = [CIv::pt(1.0, 0.0); 7];
    let mut c2p = [CIv::pt(1.0, 0.0); 7];
    let mut v1p = [CIv::pt(1.0, 0.0); 7];
    let mut v2p = [CIv::pt(1.0, 0.0); 7];
    for i in 1..7 {
        c1p[i] = c1p[i - 1].mul(c1);
        c2p[i] = c2p[i - 1].mul(c2);
        v1p[i] = v1p[i - 1].mul(v1);
        v2p[i] = v2p[i - 1].mul(v2);
    }

    let mut f_mid = CIv::zero();
    let mut df_dv1 = CIv::zero();
    let mut df_dv2 = CIv::zero();
    for p in 0..=k {
        for q in 0..=k2 {
            let coef = BINOM[k][p] * BINOM[k2][q] * COEFF_105[p + q];
            f_mid = f_mid.add(c1p[p].mul(c2p[q]).scale(coef));
            if p >= 1 {
                df_dv1 = df_dv1.add(v1p[p - 1].mul(v2p[q]).scale(coef * (p as f64)));
            }
            if q >= 1 {
                df_dv2 = df_dv2.add(v1p[p].mul(v2p[q - 1]).scale(coef * (q as f64)));
            }
        }
    }
    let encl = f_mid.add(df_dv1.mul(d1)).add(df_dv2.mul(d2));
    encl.abs().lo
}
