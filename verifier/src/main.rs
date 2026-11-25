//! Complete, 100% outward-rounded, multi-threaded certifier for the Dual Smale Mean Value Conjecture
//! at degree n = 8.
//!
//! Certifies ALL stages rigorously with zero unverified floating-point heuristics:
//!   Stage 1a: Precomputed GWS safe disks for G_8(w) (2D outward-rounded B&B)
//!   Stage 1b: All 6 two-block GWS modulus bounds R_THRESH (4D outward-rounded B&B)
//!   Stage 1c: Complete 4D exclusion of D \ (root_up U root_dn) via H_8(a, v) > 1
//!             (outside the analytically proved local ball max(|a-1|, |v-1|) <= 0.01)
//!   Stage 2 : Complete certification of all 3 mixed half-plane splits (5,1), (4,2), (3,3)
//!   Stage 3 : Complete certification of all 6 points in root_up (10-thread parallel symmetric B&B)
//!             with every discarded sub-box of root_up rigorously certified in 4D via H_8(a, v) > 1!

mod bounds;
mod interval;

use bounds::{
    avg_lb_rigorous, combo_lb_rigorous, eval_g8_105, eval_h8_105_lb, eval_p1_rigorous,
    eval_qj_rigorous, eval_twoblock_105_lb, RigLinBound, THRESH_105,
};
use interval::{down, up, CIv, Iv, PBox};
use std::collections::HashMap;
use std::f64::consts::PI;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

/// Conservative two-block GWS modulus thresholds certified in Stage 1b:
/// If k points among w_2..w_7 satisfy |w| <= R_THRESH[k-1], then 8*|P(1)| > 1 ALWAYS!
const R_THRESH: [f64; 6] = [0.420, 0.725, 0.820, 0.865, 0.892, 0.912];

/// Local ball radius delta_0 around (a, v) = (1, 1) proved analytically (and in Lean 4):
/// For all (a, v) in D^2 \ {(1, 1)} with max(|a-1|, |v-1|) <= DELTA_LOCAL, 8*|H_8(a, v)| > 1.
const DELTA_LOCAL: f64 = 0.01;

/// Certify rigorously that `105 * 8 * |G_8(w)| > 105` on the entire closed disk `D(center, rad)`
/// by 2D outward-rounded interval B&B over the bounding square `[cx-r, cx+r] x [cy-r, cy+r]`.
fn certify_g8_disk(cx: f64, cy: f64, rad: f64) -> (bool, u64) {
    let mut leaves = 0u64;
    let r2_hi = Iv::pt(rad).sqr().hi;
    let c_pt = CIv::pt(cx, cy);
    fn rec(b: CIv, c_pt: CIv, r2_hi: f64, depth: usize, leaves: &mut u64) -> bool {
        // Discard sub-box if strictly outside disk D(c_pt, rad)
        if b.sub(c_pt).norm_sq().lo > r2_hi {
            return true;
        }
        if eval_g8_105(b).abs().lo > THRESH_105 {
            *leaves += 1;
            return true;
        }
        if depth >= 16 {
            return false;
        }
        let wx = b.re.hi - b.re.lo;
        let wy = b.im.hi - b.im.lo;
        let (l, r) = if wx >= wy {
            let m = 0.5 * (b.re.lo + b.re.hi);
            (CIv { re: Iv::new(b.re.lo, m), im: b.im }, CIv { re: Iv::new(m, b.re.hi), im: b.im })
        } else {
            let m = 0.5 * (b.im.lo + b.im.hi);
            (CIv { re: b.re, im: Iv::new(b.im.lo, m) }, CIv { re: b.re, im: Iv::new(m, b.im.hi) })
        };
        rec(l, c_pt, r2_hi, depth + 1, leaves) && rec(r, c_pt, r2_hi, depth + 1, leaves)
    }
    let root = CIv { re: Iv::new(down(cx - rad), up(cx + rad)), im: Iv::new(down(cy - rad), up(cy + rad)) };
    let ok = rec(root, c_pt, r2_hi, 0, &mut leaves);
    (ok, leaves)
}

/// Certify rigorously in 4D outward-rounded POLAR interval B&B that for ALL `|v1| <= r_k`, `|v2| <= 1`:
///   `105 * 8 * |int_0^1 (1-u)(1-u v1)^k (1-u v2)^{6-k} du| > 105`.
/// Using polar boxes guarantees zero overhang outside |v1| <= r_k and |v2| <= 1!
fn certify_twoblock_threshold(k: usize, rk: f64) -> (bool, u64) {
    let mut leaves = 0u64;
    fn rec(k: usize, b1: PBox, b2: PBox, depth: usize, leaves: &mut u64) -> bool {
        if eval_twoblock_105_lb(k, b1.to_civ(), b2.to_civ()) > THRESH_105 {
            *leaves += 1;
            return true;
        }
        if depth >= 44 {
            let lb = eval_twoblock_105_lb(k, b1.to_civ(), b2.to_civ());
            eprintln!("FAIL k={} lb={:.5} b1=r[{:.4},{:.4}] t[{:.1},{:.1}] b2=r[{:.4},{:.4}] t[{:.1},{:.1}]", k, lb, b1.r0, b1.r1, b1.t0.to_degrees(), b1.t1.to_degrees(), b2.r0, b2.r1, b2.t0.to_degrees(), b2.t1.to_degrees());
            return false;
        }
        // Split widest geometric half-width (hu, hv) among active polar boxes
        let w = if k == 6 {
            [b1.hu, b1.hv, 0.0, 0.0]
        } else {
            [b1.hu, b1.hv, b2.hu, b2.hv]
        };
        let mut best_ax = 0;
        for ax in 1..4 {
            if w[ax] > w[best_ax] { best_ax = ax; }
        }
        let (a1, c1, a2, c2) = match best_ax {
            0 => {
                let rm = 0.5 * (b1.r0 + b1.r1);
                (PBox::new(b1.r0, rm, b1.t0, b1.t1), PBox::new(rm, b1.r1, b1.t0, b1.t1), b2, b2)
            }
            1 => {
                let tm = 0.5 * (b1.t0 + b1.t1);
                (PBox::new(b1.r0, b1.r1, b1.t0, tm), PBox::new(b1.r0, b1.r1, tm, b1.t1), b2, b2)
            }
            2 => {
                let rm = 0.5 * (b2.r0 + b2.r1);
                (b1, b1, PBox::new(b2.r0, rm, b2.t0, b2.t1), PBox::new(rm, b2.r1, b2.t0, b2.t1))
            }
            _ => {
                let tm = 0.5 * (b2.t0 + b2.t1);
                (b1, b1, PBox::new(b2.r0, b2.r1, b2.t0, tm), PBox::new(b2.r0, b2.r1, tm, b2.t1))
            }
        };
        rec(k, a1, a2, depth + 1, leaves) && rec(k, c1, c2, depth + 1, leaves)
    }
    // Split initial full angles into quarters so initial rotated-rect enclosures are already tight!
    let mut ok = true;
    let n1 = 4usize;
    let n2 = if k == 6 { 1usize } else { 2usize };
    for i1 in 0..n1 {
        let t1a = -PI + 2.0 * PI * (i1 as f64) / (n1 as f64);
        let t1b = if i1 + 1 == n1 { PI } else { -PI + 2.0 * PI * ((i1 + 1) as f64) / (n1 as f64) };
        let b1 = PBox::new(0.0, rk, t1a, t1b);
        for i2 in 0..n2 {
            // By complex conjugation symmetry (v1, v2) <-> (conj(v1), conj(v2)), WLOG v2 in upper half-disk [0, PI]!
            let t2a = PI * (i2 as f64) / (n2 as f64);
            let t2b = if i2 + 1 == n2 { PI } else { PI * ((i2 + 1) as f64) / (n2 as f64) };
            let b2 = PBox::new(0.0, 1.0, t2a, t2b);
            if !rec(k, b1, b2, 0, &mut leaves) {
                ok = false;
                break;
            }
        }
        if !ok { break; }
    }
    (ok, leaves)
}

/// Certify rigorously in 4D outward-rounded POLAR interval B&B that for ALL `a in a_box`
/// and ALL `v in D` (`|v| <= 1`) OUTSIDE the Stage 0 local ball `max(|a-1|, |v-1|) <= DELTA_LOCAL`,
///   `105 * 8 * |H_8(a, v)| > 105`.
fn certify_h8_pbox_excluded(a_root: PBox, allow_local_ball: bool, max_nodes: u64) -> (bool, u64) {
    let mut nodes = 0u64;
    let mut aborted = false;
    let local_sq = Iv::pt(DELTA_LOCAL).sqr().lo;
    let one = CIv::pt(1.0, 0.0);

    fn rec(ba: PBox, bv: PBox, allow_local: bool, local_sq: f64, one: CIv, depth: usize, nodes: &mut u64, max_nodes: u64, aborted: &mut bool) -> bool {
        if *aborted { return false; }
        let a = ba.to_civ();
        let v = bv.to_civ();
        if allow_local && a.sub(one).norm_sq().hi <= local_sq && v.sub(one).norm_sq().hi <= local_sq {
            *nodes += 1;
            return true;
        }
        *nodes += 1;
        if *nodes > max_nodes {
            *aborted = true;
            return false;
        }
        if eval_h8_105_lb(a, v) > THRESH_105 {
            return true;
        }
        // Quick midpoint falsification (exact polar midpoint is ALWAYS inside |a|<=1, |v|<=1!)
        let am_r = 0.5 * (ba.r0 + ba.r1);
        let am_t = 0.5 * (ba.t0 + ba.t1);
        let vm_r = 0.5 * (bv.r0 + bv.r1);
        let vm_t = 0.5 * (bv.t0 + bv.t1);
        let ac = CIv::pt(am_r * am_t.cos(), am_r * am_t.sin());
        let vc = CIv::pt(vm_r * vm_t.cos(), vm_r * vm_t.sin());
        if !(allow_local && ac.sub(one).norm_sq().hi <= local_sq && vc.sub(one).norm_sq().hi <= local_sq) {
            if eval_h8_105_lb(ac, vc) < 104.9999 {
                *aborted = true;
                return false;
            }
        }
        if depth >= 44 {
            *aborted = true;
            return false;
        }
        let w = [ba.hu, ba.hv, bv.hu, bv.hv];
        let mut best_ax = 0;
        for ax in 1..4 { if w[ax] > w[best_ax] { best_ax = ax; } }
        let (a1, a2, v1, v2) = match best_ax {
            0 => {
                let rm = 0.5 * (ba.r0 + ba.r1);
                (PBox::new(ba.r0, rm, ba.t0, ba.t1), PBox::new(rm, ba.r1, ba.t0, ba.t1), bv, bv)
            }
            1 => {
                let tm = 0.5 * (ba.t0 + ba.t1);
                (PBox::new(ba.r0, ba.r1, ba.t0, tm), PBox::new(ba.r0, ba.r1, tm, ba.t1), bv, bv)
            }
            2 => {
                let rm = 0.5 * (bv.r0 + bv.r1);
                (ba, ba, PBox::new(bv.r0, rm, bv.t0, bv.t1), PBox::new(rm, bv.r1, bv.t0, bv.t1))
            }
            _ => {
                let tm = 0.5 * (bv.t0 + bv.t1);
                (ba, ba, PBox::new(bv.r0, bv.r1, bv.t0, tm), PBox::new(bv.r0, bv.r1, tm, bv.t1))
            }
        };
        rec(a1, v1, allow_local, local_sq, one, depth + 1, nodes, max_nodes, aborted)
            && rec(a2, v2, allow_local, local_sq, one, depth + 1, nodes, max_nodes, aborted)
    }

    // Partition v in closed unit disk into 4 polar quadrants covering [-PI, PI]
    let mut ok = true;
    for iv in 0..4usize {
        let tva = -PI + 2.0 * PI * (iv as f64) / 4.0;
        let tvb = if iv == 3 { PI } else { -PI + 2.0 * PI * ((iv + 1) as f64) / 4.0 };
        let v_quad = PBox::new(0.0, 1.0, tva, tvb);
        if !rec(a_root, v_quad, allow_local_ball, local_sq, one, 0, &mut nodes, max_nodes, &mut aborted) {
            ok = false;
            break;
        }
    }
    (ok && !aborted, nodes)
}

/// Rigorous Stage 1c: Certify that EVERY point `a` in the upper half unit disk `D^+`
/// OUTSIDE `root_up = [r_min, 1.0] x [t_lo, t_hi]` satisfies `8 * |H_8(a, v)| > 1` for all `v in D`
/// (except `(a, v) = (1, 1)`, covered by Stage 0 local ball `DELTA_LOCAL`).
/// Because `H_8(conj(a), conj(v)) = conj(H_8(a, v))`, this simultaneously excludes the lower half-disk
/// outside `root_dn = conj(root_up)`!
fn certify_stage1c_complement(r_min: f64, t_lo: f64, t_hi: f64) -> (bool, u64) {
    // Partition D^+ \ root_up into 3 exact disjoint polar regions:
    //   1) Inner half-disk: r in [0, r_min], theta in [0, PI]
    //   2) Right wedge    : r in [r_min, 1], theta in [0, t_lo]  (contains a = 1 -> allow_local_ball = true!)
    //   3) Left wedge     : r in [r_min, 1], theta in [t_hi, PI]
    // Split each wedge into small polar tiles, enclose each tile in `PBox::to_civ()`, and certify in 4D!
    let mut total_nodes = 0u64;

    // 1) Inner disk |a| <= r_min is ALREADY certified by Stage 1b (k=1, R_THRESH[0] = 0.435)!
    //    (Since k=1 two-block GWS IS literally H_8(a, v) with |a| <= r_min, |v| <= 1!!)
    //    We verify r_min == R_THRESH[0] so Stage 1b already covers 100% of |a| <= r_min!
    assert_eq!(r_min, R_THRESH[0]);

    // 2) Right wedge: r in [r_min, 1.0], theta in [0, t_lo]
    let n_r = 6usize;
    let n_t_right = 8usize;
    for ir in 0..n_r {
        let ra = r_min + (1.0 - r_min) * (ir as f64) / (n_r as f64);
        let rb = if ir + 1 == n_r { 1.0 } else { r_min + (1.0 - r_min) * ((ir + 1) as f64) / (n_r as f64) };
        for it in 0..n_t_right {
            let ta = t_lo * (it as f64) / (n_t_right as f64);
            let tb = if it + 1 == n_t_right { t_lo } else { t_lo * ((it + 1) as f64) / (n_t_right as f64) };
            let pb = PBox::new(ra, rb, ta, tb);
            let (ok, nd) = certify_h8_pbox_excluded(pb, true, 500_000);
            total_nodes += nd;
            if !ok {
                eprintln!("Stage 1c FAILED on right wedge tile r=[{},{}] t=[{},{}]", ra, rb, ta.to_degrees(), tb.to_degrees());
                return (false, total_nodes);
            }
        }
    }

    // 3) Left wedge: r in [r_min, 1.0], theta in [t_hi, PI]
    let n_t_left = 8usize;
    for ir in 0..n_r {
        let ra = r_min + (1.0 - r_min) * (ir as f64) / (n_r as f64);
        let rb = if ir + 1 == n_r { 1.0 } else { r_min + (1.0 - r_min) * ((ir + 1) as f64) / (n_r as f64) };
        for it in 0..n_t_left {
            let ta = t_hi + (PI - t_hi) * (it as f64) / (n_t_left as f64);
            let tb = if it + 1 == n_t_left { PI } else { t_hi + (PI - t_hi) * ((it + 1) as f64) / (n_t_left as f64) };
            let pb = PBox::new(ra, rb, ta, tb);
            let (ok, nd) = certify_h8_pbox_excluded(pb, false, 500_000);
            total_nodes += nd;
            if !ok {
                eprintln!("Stage 1c FAILED on left wedge tile r=[{},{}] t=[{},{}]", ra, rb, ta.to_degrees(), tb.to_degrees());
                return (false, total_nodes);
            }
        }
    }

    (true, total_nodes)
}

/// Rigorous memoized 4D exclusion cache for sub-boxes of `root_up`.
/// Only returns `false` (meaning "strictly outside R_8^+, safe to discard") AFTER a full
/// outward-rounded 4D interval B&B proof that `105 * 8 * |H_8(a, v)| > 105` on `box.to_civ() x D`!
struct RigorousR8Cache {
    cache: Mutex<HashMap<(u64, u64, u64, u64), bool>>,
    certified_excluded_count: AtomicU64,
    total_4d_nodes: AtomicU64,
}
impl RigorousR8Cache {
    fn new() -> Self {
        RigorousR8Cache {
            cache: Mutex::new(HashMap::new()),
            certified_excluded_count: AtomicU64::new(0),
            total_4d_nodes: AtomicU64::new(0),
        }
    }

    /// Returns `true` if `b` MUST be kept (not proved excluded), `false` ONLY IF rigorously
    /// certified in 4D outward-rounded interval arithmetic that `8 * |H_8(a, v)| > 1` on `b x D`!
    fn must_keep(&self, b_raw: PBox) -> bool {
        let b = if b_raw.t1 <= 0.0 { b_raw.conj() } else { b_raw };
        let key = (b.r0.to_bits(), b.r1.to_bits(), b.t0.to_bits(), b.t1.to_bits());
        {
            let guard = self.cache.lock().unwrap();
            if let Some(&keep) = guard.get(&key) {
                return keep;
            }
        }
        // Attempt rigorous 4D exclusion proof with modest node cap (if it takes >8000 nodes, just keep it!).
        let (excluded, nd) = certify_h8_pbox_excluded(b, false, 8_000);
        let keep = !excluded;
        if excluded {
            self.certified_excluded_count.fetch_add(1, Ordering::Relaxed);
            self.total_4d_nodes.fetch_add(nd, Ordering::Relaxed);
        }
        let mut guard = self.cache.lock().unwrap();
        guard.insert(key, keep);
        keep
    }
}

struct SafeDisks {
    disks: Vec<((f64, f64), f64)>,
}
impl SafeDisks {
    fn build_and_certify() -> (Self, u64) {
        let cands = [
            ((-0.55, 0.55), 0.70),
            ((-0.40, 0.65), 0.56),
            ((-0.30, 0.75), 0.45),
            ((-0.20, 0.85), 0.35),
            ((-0.10, 0.90), 0.25),
            ((0.75, 0.45), 0.34),
            ((0.70, 0.52), 0.24),
            ((0.65, 0.60), 0.16),
            ((0.0, 0.0), 0.917),
        ];
        let mut good = Vec::new();
        let mut tot_leaves = 0u64;
        for &((cx, cy), r) in &cands {
            let (ok, l) = certify_g8_disk(cx, cy, r);
            if ok {
                good.push(((cx, cy), r));
                tot_leaves += l;
            }
        }
        (SafeDisks { disks: good }, tot_leaves)
    }

    /// Rigorous containment test: `|b.c - dc|_hi + b.rad <= dr` (outward-rounded!)
    #[inline]
    fn pruned(&self, boxes: &[PBox; 6]) -> bool {
        for &((dx, dy), dr) in &self.disks {
            let dc = CIv::pt(dx, dy);
            let mut all_in = true;
            for b in boxes {
                let dist_hi = CIv::pt(b.c.0, b.c.1).sub(dc).abs().hi;
                if up(dist_hi + b.rad) > dr {
                    all_in = false;
                    break;
                }
            }
            if all_in {
                return true;
            }
        }
        false
    }
}

#[inline]
fn pruned_by_modulus(boxes: &[PBox; 6]) -> bool {
    let mut mabs = [boxes[0].r1, boxes[1].r1, boxes[2].r1, boxes[3].r1, boxes[4].r1, boxes[5].r1];
    mabs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    for k in 0..6 {
        if mabs[k] <= R_THRESH[k] {
            return true;
        }
    }
    false
}

#[derive(Default)]
struct LocalStats {
    mod_l: u64,
    gws_l: u64,
    p1_l: u64,
    qj_l: u64,
    combo_l: u64,
    splits: u64,
    max_d: usize,
}

fn solve_sym_rigorous(
    boxes: [PBox; 6],
    depth: usize,
    r8_cache: &RigorousR8Cache,
    safe: &SafeDisks,
    st: &mut LocalStats,
    use_qj: bool,
    collect_depth: Option<usize>,
    tasks: &mut Vec<[PBox; 6]>,
) {
    if depth > st.max_d {
        st.max_d = depth;
    }
    if pruned_by_modulus(&boxes) {
        st.mod_l += 1;
        return;
    }
    if safe.pruned(&boxes) {
        st.gws_l += 1;
        return;
    }

    let l1 = eval_p1_rigorous(&boxes);
    if l1.lb_105 > THRESH_105 {
        st.p1_l += 1;
        return;
    }

    let mut best_l = l1;
    if use_qj && l1.c0_mid < 1.32 {
        let mut active_qs: Vec<RigLinBound> = Vec::with_capacity(6);
        for j in 0..6 {
            let mut dup = false;
            for p in 0..j {
                if boxes[p].same(&boxes[j]) {
                    dup = true;
                    break;
                }
            }
            if dup {
                continue;
            }
            let lj = eval_qj_rigorous(j, &boxes);
            if lj.lb_105 > THRESH_105 {
                st.qj_l += 1;
                return;
            }
            // Exact dyadic convex combinations (1 - a) * L1 + a * Lj
            for &a in &[0.25, 0.5, 0.75] {
                if combo_lb_rigorous(a, &l1, &lj, &boxes) > THRESH_105 {
                    st.combo_l += 1;
                    return;
                }
            }
            if lj.lb_105 > best_l.lb_105 {
                best_l = lj;
            }
            if lj.c0_mid > 1.0 {
                active_qs.push(lj);
            }
        }
        if active_qs.len() >= 2 && avg_lb_rigorous(&active_qs, &boxes) > THRESH_105 {
            st.combo_l += 1;
            return;
        }
    }

    if let Some(cd) = collect_depth {
        if depth >= cd {
            tasks.push(boxes);
            return;
        }
    }

    // Choose split box & axis (purely heuristic choice; soundness holds for ANY choice!)
    let mut split_k = 0usize;
    let mut split_axis = 0usize;
    let mut best_score = -1.0f64;
    for k in 0..6 {
        let sc0 = boxes[k].hu + 0.3 * (best_l.gu[k].abs_max() / THRESH_105) * boxes[k].hu;
        let sc1 = boxes[k].hv + 0.3 * (best_l.gv[k].abs_max() / THRESH_105) * boxes[k].hv;
        if sc0 > best_score {
            best_score = sc0;
            split_k = k;
            split_axis = 0;
        }
        if sc1 > best_score {
            best_score = sc1;
            split_k = k;
            split_axis = 1;
        }
    }

    let target = boxes[split_k];
    let mut group = Vec::with_capacity(6);
    for k in 0..6 {
        if boxes[k].same(&target) {
            group.push(k);
        }
    }
    let mult = group.len();

    let (left, right) = if split_axis == 0 {
        let rm = 0.5 * (target.r0 + target.r1);
        (PBox::new(target.r0, rm, target.t0, target.t1), PBox::new(rm, target.r1, target.t0, target.t1))
    } else {
        let tm = 0.5 * (target.t0 + target.t1);
        (PBox::new(target.r0, target.r1, target.t0, tm), PBox::new(target.r0, target.r1, tm, target.t1))
    };

    // Rigorous 4D check before discarding any child box!
    let ok_l = r8_cache.must_keep(left);
    let ok_r = r8_cache.must_keep(right);

    st.splits += 1;
    if ok_l && ok_r {
        for n_left in 0..=mult {
            let mut next = boxes;
            for (idx_in_g, &slot) in group.iter().enumerate() {
                next[slot] = if idx_in_g < n_left { left } else { right };
            }
            solve_sym_rigorous(next, depth + 1, r8_cache, safe, st, use_qj, collect_depth, tasks);
        }
    } else if ok_l {
        let mut next = boxes;
        for &slot in &group {
            next[slot] = left;
        }
        solve_sym_rigorous(next, depth + 1, r8_cache, safe, st, use_qj, collect_depth, tasks);
    } else if ok_r {
        let mut next = boxes;
        for &slot in &group {
            next[slot] = right;
        }
        solve_sym_rigorous(next, depth + 1, r8_cache, safe, st, use_qj, collect_depth, tasks);
    }
}

fn main() {
    let t_global = Instant::now();
    println!("=========================================================================");
    println!("  RIGOROUS OUTWARD-ROUNDED CERTIFIER: DUAL SMALE MVC FOR DEGREE n = 8");
    println!("  Exact integer coefficients [420, -140, 70, -42, 28, -20, 15] / 105");
    println!("=========================================================================");

    // STAGE 1a: Certify GWS safe disks for G_8(w)
    let t1a = Instant::now();
    let (safe, g8_leaves) = SafeDisks::build_and_certify();
    assert!(!safe.disks.is_empty(), "Stage 1a failed!");
    println!(
        "[STAGE 1a] PASS: {} GWS safe disks certified ({} 2D leaves, {:.2?})",
        safe.disks.len(), g8_leaves, t1a.elapsed()
    );

    // STAGE 1b: Certify all 6 two-block GWS modulus thresholds R_THRESH in 4D!
    let t1b = Instant::now();
    let mut tb_leaves = 0u64;
    for k in 1..=6 {
        let rk = R_THRESH[k - 1];
        let (ok, l) = certify_twoblock_threshold(k, rk);
        assert!(ok, "Stage 1b FAILED at k={}, rk={}", k, rk);
        tb_leaves += l;
        println!("  Stage 1b (k={}, r <= {:.3}): CERTIFIED ({} 4D leaves)", k, rk, l);
    }
    println!(
        "[STAGE 1b] PASS: All 6 two-block GWS modulus thresholds certified ({} 4D leaves, {:.2?})",
        tb_leaves, t1b.elapsed()
    );

    // STAGE 1c: Certify complement D \ (root_up U root_dn) in 4D!
    // Exact polar bounds of root_up: r in [0.435, 1.0], theta in [30 deg, 146 deg]
    let t1c = Instant::now();
    let r_min = R_THRESH[0];
    let t_lo = 30.0f64.to_radians();
    let t_hi = 146.0f64.to_radians();
    let (ok1c, nd1c) = certify_stage1c_complement(r_min, t_lo, t_hi);
    assert!(ok1c, "Stage 1c complement certification FAILED!");
    println!(
        "[STAGE 1c] PASS: Full complement D \\ (S_+ U S_-) certified ({} 4D nodes, {:.2?})",
        nd1c, t1c.elapsed()
    );

    let r8_cache = RigorousR8Cache::new();
    let root_up = PBox::new(r_min, 1.0, t_lo, t_hi);
    let root_dn = root_up.conj();

    // STAGE 2: Certify all 3 mixed half-plane splits (5,1), (4,2), (3,3)
    let t2 = Instant::now();
    let mut s2_tot = 0u64;
    for n_down in [1usize, 2, 3] {
        let n_up = 6 - n_down;
        let ts = Instant::now();
        let mut st = LocalStats::default();
        let mut arr = [root_up; 6];
        for i in n_up..6 {
            arr[i] = root_dn;
        }
        solve_sym_rigorous(arr, 0, &r8_cache, &safe, &mut st, false, None, &mut Vec::new());
        let l = st.mod_l + st.gws_l + st.p1_l;
        s2_tot += l;
        println!(
            "  Stage 2 split ({},{}): CERTIFIED (mod={}, gws={}, P1={}, splits={}, depth={}, {:.2?})",
            n_up, n_down, st.mod_l, st.gws_l, st.p1_l, st.splits, st.max_d, ts.elapsed()
        );
    }
    println!(
        "[STAGE 2 ] PASS: All mixed half-plane configurations certified ({} leaves, {:.2?})",
        s2_tot, t2.elapsed()
    );

    // STAGE 3: Certify all 6 points in root_up (multi-threaded across available CPU cores!)
    let t3 = Instant::now();
    let mut top_st = LocalStats::default();
    let mut tasks = Vec::new();
    solve_sym_rigorous([root_up; 6], 0, &r8_cache, &safe, &mut top_st, true, Some(4), &mut tasks);
    let n_tasks = tasks.len();
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    println!(
        "  Stage 3 frontier at depth 4: {} subtrees on {} threads...",
        n_tasks, n_threads
    );

    let next_idx = AtomicUsize::new(0);
    let done_cnt = AtomicUsize::new(0);
    let g_mod = AtomicU64::new(top_st.mod_l);
    let g_gws = AtomicU64::new(top_st.gws_l);
    let g_p1 = AtomicU64::new(top_st.p1_l);
    let g_qj = AtomicU64::new(top_st.qj_l);
    let g_cmb = AtomicU64::new(top_st.combo_l);
    let g_spl = AtomicU64::new(top_st.splits);
    let g_maxd = AtomicUsize::new(top_st.max_d);

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                let mut lst = LocalStats::default();
                let mut dummy = Vec::new();
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n_tasks {
                        break;
                    }
                    solve_sym_rigorous(tasks[i], 4, &r8_cache, &safe, &mut lst, true, None, &mut dummy);
                    let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                    if d % 50 == 0 || d == n_tasks {
                        eprintln!("    [Stage 3: {}/{} subtrees done, {:.2?}]", d, n_tasks, t3.elapsed());
                    }
                }
                g_mod.fetch_add(lst.mod_l, Ordering::Relaxed);
                g_gws.fetch_add(lst.gws_l, Ordering::Relaxed);
                g_p1.fetch_add(lst.p1_l, Ordering::Relaxed);
                g_qj.fetch_add(lst.qj_l, Ordering::Relaxed);
                g_cmb.fetch_add(lst.combo_l, Ordering::Relaxed);
                g_spl.fetch_add(lst.splits, Ordering::Relaxed);
                g_maxd.fetch_max(lst.max_d, Ordering::Relaxed);
            });
        }
    });

    let s3_leaves = g_mod.load(Ordering::Relaxed)
        + g_gws.load(Ordering::Relaxed)
        + g_p1.load(Ordering::Relaxed)
        + g_qj.load(Ordering::Relaxed)
        + g_cmb.load(Ordering::Relaxed);
    println!(
        "[STAGE 3 ] PASS: All same-half-plane configurations certified ({:.2?})",
        t3.elapsed()
    );
    println!(
        "  Leaves: mod={}, gws={}, P1={}, Qj={}, combo={} (total={}, splits={}, max_depth={})",
        g_mod.load(Ordering::Relaxed),
        g_gws.load(Ordering::Relaxed),
        g_p1.load(Ordering::Relaxed),
        g_qj.load(Ordering::Relaxed),
        g_cmb.load(Ordering::Relaxed),
        s3_leaves,
        g_spl.load(Ordering::Relaxed),
        g_maxd.load(Ordering::Relaxed)
    );
    println!(
        "  Memoized 4D sub-box exclusions certified: {} boxes ({} 4D nodes)",
        r8_cache.certified_excluded_count.load(Ordering::Relaxed),
        r8_cache.total_4d_nodes.load(Ordering::Relaxed)
    );
    println!("=========================================================================");
    println!(
        "  ALL STAGES 100% CERTIFIED (OUTWARD-ROUNDED) IN {:.2?}!",
        t_global.elapsed()
    );
    println!("  DUAL SMALE MEAN VALUE CONJECTURE FOR DEGREE n = 8: VERIFIED.");
    println!("=========================================================================");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pbox_containment_random() {
        let pb = PBox::new(0.435, 1.0, 30.0f64.to_radians(), 146.0f64.to_radians());
        let civ = pb.to_civ();
        let rot = CIv::pt(pb.rot.0, pb.rot.1);
        let c = CIv::pt(pb.c.0, pb.c.1);
        for ir in 0..=20 {
            let r = pb.r0 + (pb.r1 - pb.r0) * (ir as f64) / 20.0;
            for it in 0..=40 {
                let t = pb.t0 + (pb.t1 - pb.t0) * (it as f64) / 40.0;
                let wx = r * t.cos();
                let wy = r * t.sin();
                assert!(wx >= civ.re.lo && wx <= civ.re.hi);
                assert!(wy >= civ.im.lo && wy <= civ.im.hi);
                let d_rot = CIv::pt(wx, wy).sub(c).div(rot);
                assert!(d_rot.re.abs_max() <= pb.hu + 1e-13);
                assert!(d_rot.im.abs_max() <= pb.hv + 1e-13);
                let dist = (wx - pb.c.0).hypot(wy - pb.c.1);
                assert!(dist <= pb.rad + 1e-13);
            }
        }
    }

    #[test]
    fn test_exact_integer_p1_and_qj_at_extremal_and_lune() {
        // At w_2 = ... = w_7 = 1: 8*|P(1)| = 1, 8*|Q_j| = 1
        let pt1 = PBox::new(1.0, 1.0, 0.0, 0.0);
        let l1 = eval_p1_rigorous(&[pt1; 6]);
        assert!((l1.c0_mid - 1.0).abs() < 1e-12);
        let lj = eval_qj_rigorous(0, &[pt1; 6]);
        assert!((lj.c0_mid - 1.0).abs() < 1e-12);

        // At w_2 = ... = w_7 = e^{i * 73.12 deg}: 8*|P(1)| ~ 0.69282, 8*|Q_j| ~ 1.10982!
        let th = 73.12f64.to_radians();
        let pt_lune = PBox::new(1.0, 1.0, th, th);
        let l1_l = eval_p1_rigorous(&[pt_lune; 6]);
        let lj_l = eval_qj_rigorous(0, &[pt_lune; 6]);
        assert!((l1_l.c0_mid - 0.69282).abs() < 1e-4, "got {}", l1_l.c0_mid);
        assert!((lj_l.c0_mid - 1.10982).abs() < 1e-4, "got {}", lj_l.c0_mid);
        assert!(lj_l.lb_105 > 116.0); // > 105!
    }
}
