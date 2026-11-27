/-
  DualSmale/PureKernel.lean

  ZERO-MATHLIB pure-computable exact-Int kernel checker, Pythagorean unit-circle grids,
  inductive certificate trees, and O(1) tree combiners.

  Depends ONLY on Lean's `Init` library (zero Mathlib imports), allowing all 40+
  certificate modules to verify in parallel with ~50 MB RAM per worker instead of 3.7 GB!
-/

namespace DualSmale

/-- Global fixed-point scale `S = 2^20 = 1048576`. -/
def S : Int := 1048576


/-- Gaussian integer representing `(re + i * im) / S` (or unscaled integer complex number). -/
structure GInt where
  re : Int
  im : Int
  deriving Repr, Inhabited, BEq

def GInt.add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def GInt.sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def GInt.mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def GInt.conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def GInt.scale (k : Int) (a : GInt) : GInt := ⟨k * a.re, k * a.im⟩
def GInt.normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

/-- 3-step Newton upper bound on `sqrt(re^2 + im^2)` (always `≥ 1`). -/
def isqrtUpper (re im : Int) : Int :=
  let a := re.natAbs
  let b := im.natAbs
  let n := a * a + b * b
  let x0 := a + b
  if x0 == 0 then 1 else
  let x1 := (x0 + n / x0) / 2 + 1
  let x2 := (x1 + n / x1) / 2 + 1
  let x3 := (x2 + n / x2) / 2 + 1
  Int.ofNat x3

/-- Upper bound on `sqrt(re^2 + im^2)` returning `0` on `(0, 0)`. -/
def normUpper (re im : Int) : Int :=
  if re == 0 && im == 0 then 0 else isqrtUpper re im

/-- Ceiling division `(a + b - 1) / b` for `a ≥ 0, b > 0`. -/
def cdiv (a b : Int) : Int := (a + b - 1) / b

/-- Exact integer Schur-Cohn criterion for degree 1..6 polynomials. -/
def schurStep (p : List GInt) : Bool × List GInt :=
  match p with
  | [] => (false, [])
  | [a0] => (a0.normSq > 0, [a0])
  | a0 :: rest =>
    let ad := rest.getLast!
    if a0.normSq <= ad.normSq then (false, [])
    else
      let a0c := a0.conj
      let rec go : List GInt → List GInt → Nat → List GInt
        | x :: xs, y :: ys, n + 1 =>
          (GInt.sub (GInt.mul a0c x) (GInt.mul ad y.conj)) :: go xs ys n
        | _, _, _ => []
      (true, go p p.reverse rest.length)

def schurCohn4 (c0 c1 c2 c3 c4 : GInt) : Bool :=
  if c0.normSq <= c4.normSq then false else
  let a0 := c0.conj
  let b0 := GInt.sub (GInt.mul a0 c0) (GInt.mul c4 c4.conj)
  let b1 := GInt.sub (GInt.mul a0 c1) (GInt.mul c4 c3.conj)
  let b2 := GInt.sub (GInt.mul a0 c2) (GInt.mul c4 c2.conj)
  let b3 := GInt.sub (GInt.mul a0 c3) (GInt.mul c4 c1.conj)
  if b0.normSq <= b3.normSq then false else
  let b0c := b0.conj
  let d0 := GInt.sub (GInt.mul b0c b0) (GInt.mul b3 b3.conj)
  let d1 := GInt.sub (GInt.mul b0c b1) (GInt.mul b3 b2.conj)
  let d2 := GInt.sub (GInt.mul b0c b2) (GInt.mul b3 b1.conj)
  if d0.normSq <= d2.normSq then false else
  let d0c := d0.conj
  let e0 := GInt.sub (GInt.mul d0c d0) (GInt.mul d2 d2.conj)
  let e1 := GInt.sub (GInt.mul d0c d1) (GInt.mul d2 d1.conj)
  e0.normSq > e1.normSq

def schurCohn5 (c0 c1 c2 c3 c4 c5 : GInt) : Bool :=
  if c0.normSq <= c5.normSq then false else
  let a0 := c0.conj
  let b0 := GInt.sub (GInt.mul a0 c0) (GInt.mul c5 c5.conj)
  let b1 := GInt.sub (GInt.mul a0 c1) (GInt.mul c5 c4.conj)
  let b2 := GInt.sub (GInt.mul a0 c2) (GInt.mul c5 c3.conj)
  let b3 := GInt.sub (GInt.mul a0 c3) (GInt.mul c5 c2.conj)
  let b4 := GInt.sub (GInt.mul a0 c4) (GInt.mul c5 c1.conj)
  schurCohn4 b0 b1 b2 b3 b4

def schurCohn6 (c0 c1 c2 c3 c4 c5 c6 : GInt) : Bool :=
  if c0.normSq <= c6.normSq then false else
  let a0 := c0.conj
  let b0 := GInt.sub (GInt.mul a0 c0) (GInt.mul c6 c6.conj)
  let b1 := GInt.sub (GInt.mul a0 c1) (GInt.mul c6 c5.conj)
  let b2 := GInt.sub (GInt.mul a0 c2) (GInt.mul c6 c4.conj)
  let b3 := GInt.sub (GInt.mul a0 c3) (GInt.mul c6 c3.conj)
  let b4 := GInt.sub (GInt.mul a0 c4) (GInt.mul c6 c2.conj)
  let b5 := GInt.sub (GInt.mul a0 c5) (GInt.mul c6 c1.conj)
  schurCohn5 b0 b1 b2 b3 b4 b5

def schurCohnList : List GInt → Bool
  | [c0, c1, c2, c3, c4] => schurCohn4 c0 c1 c2 c3 c4
  | [c0, c1, c2, c3, c4, c5] => schurCohn5 c0 c1 c2 c3 c4 c5
  | [c0, c1, c2, c3, c4, c5, c6] => schurCohn6 c0 c1 c2 c3 c4 c5 c6
  | _ => false

/-- Exact Pythagorean unit-circle point `(a + i*b)/c` with arc radius `du / S`. -/
structure PythPt where
  a : Int
  b : Int
  c : Int
  du : Int
  deriving Repr, Inhabited

/-- Exact degree-`d` polynomial evaluation `(P(u), u*P'(u), u^2*P''(u), c^d)` scaled by `c^d`,
    for `u = (a + i*b)/c` and `cc` of length `d + 1 ≤ 7`. -/
def evalPolyDerivs (cc : List GInt) (a b c : Int) : GInt × GInt × GInt × Int :=
  let u : GInt := ⟨a, b⟩
  let rec go (rem : List GInt) (k : Int) (p0 ud1 u2d2 upow : GInt) (cd : Int) :
      GInt × GInt × GInt × Int :=
    match rem with
    | [] => (p0, ud1, u2d2, cd)
    | ck :: rest =>
      -- Multiply previous accumulators by c, add ck * upow!
      let term := GInt.mul ck upow
      let p0' := GInt.add (GInt.scale c p0) term
      let ud1' := GInt.add (GInt.scale c ud1) (GInt.scale k term)
      let u2d2' := GInt.add (GInt.scale c u2d2) (GInt.scale (k * (k - 1)) term)
      match rest with
      | [] => (p0', ud1', u2d2', cd * c)
      | _ => go rest (k + 1) p0' ud1' u2d2' (GInt.mul upow u) (cd * c)
  match cc with
  | [] => (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 1)
  | c0 :: rest => go rest 1 c0 ⟨0, 0⟩ ⟨0, 0⟩ u 1

/-- Check `n ≥ 0 ∧ n * n ≥ g.normSq` (self-verifying norm upper bound!). -/
def normUpperChecked (g : GInt) : Bool × Int :=
  let n := normUpper g.re g.im
  (n >= 0 && n * n >= g.normSq, n)

/-- Compute `L3 = ∑_{k≥3} k(k-1)(k-2) ‖c_k‖` with self-check. -/
def computeL3 : List GInt → Bool × Int
  | [_, _, _, c3, c4] =>
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    (ok3 && ok4, 6 * n3 + 24 * n4)
  | [_, _, _, c3, c4, c5] =>
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    let (ok5, n5) := normUpperChecked c5
    (ok3 && ok4 && ok5, 6 * n3 + 24 * n4 + 60 * n5)
  | [_, _, _, c3, c4, c5, c6] =>
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    let (ok5, n5) := normUpperChecked c5
    let (ok6, n6) := normUpperChecked c6
    (ok3 && ok4 && ok5 && ok6, 6 * n3 + 24 * n4 + 60 * n5 + 120 * n6)
  | _ => (false, 0)

/-- Compute `L2 = ∑_{k≥2} k(k-1) ‖c_k‖` with self-check (supports empty, len 5, 6, 7). -/
def computeL2 : List GInt → Bool × Int
  | [] => (true, 0)
  | [_, _, c2, c3, c4] =>
    let (ok2, n2) := normUpperChecked c2
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    (ok2 && ok3 && ok4, 2 * n2 + 6 * n3 + 12 * n4)
  | [_, _, c2, c3, c4, c5] =>
    let (ok2, n2) := normUpperChecked c2
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    let (ok5, n5) := normUpperChecked c5
    (ok2 && ok3 && ok4 && ok5, 2 * n2 + 6 * n3 + 12 * n4 + 20 * n5)
  | [_, _, c2, c3, c4, c5, c6] =>
    let (ok2, n2) := normUpperChecked c2
    let (ok3, n3) := normUpperChecked c3
    let (ok4, n4) := normUpperChecked c4
    let (ok5, n5) := normUpperChecked c5
    let (ok6, n6) := normUpperChecked c6
    (ok2 && ok3 && ok4 && ok5 && ok6, 2 * n2 + 6 * n3 + 12 * n4 + 20 * n5 + 30 * n6)
  | _ => (false, 0)

/-- Per-variable perturbation bound at a single grid point `pt`. -/
def checkPerturbPt (p0c : GInt) (r cd : Int) (g_cc : List GInt)
    (L2_g hx hy r_ub : Int) (pt : PythPt) (dmode : Bool) : Bool × Int × Int :=
  if g_cc.isEmpty then (true, 0, 0)
  else
    let (g0, gud1, _, _) := evalPolyDerivs g_cc pt.a pt.b pt.c
    let (ok_gd1, n_gd1) := normUpperChecked gud1
    let ec := cdiv (n_gd1 * r_ub * pt.du) (S * S) + cdiv (L2_g * cd * r_ub * (pt.du * pt.du)) (2 * (S * S * S))
    if dmode then
      let (ok_g0, n_g0) := normUpperChecked g0
      (ok_gd1 && ok_g0, cdiv (n_g0 * r_ub) S, ec)
    else
      let q := GInt.mul p0c g0
      (ok_gd1, cdiv (Int.ofNat q.re.natAbs * hx + Int.ofNat q.im.natAbs * hy) (r * S), ec)

/-- Single-point circle check helper (cleanly factored for fast Lean elaboration). -/
def checkPolyCirclePt (cc d2_cc d3_cc : List GInt)
    (L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Int)
    (skipNear1 diskMode2 : Bool) (pt : PythPt) : Bool :=
  if pt.c <= 0 || pt.du < 0 then false else
  let skip : Bool :=
    if skipNear1 then
      let (ok_u1, n_u1) := normUpperChecked ⟨pt.a - pt.c, pt.b⟩
      ok_u1 && 4 * (n_u1 * S + pt.du * pt.c) <= S * pt.c
    else false
  if skip then true else
  let (p0, ud1, u2d2, cd) := evalPolyDerivs cc pt.a pt.b pt.c
  let r := isqrtUpper p0.re p0.im
  let p0c := p0.conj
  let z1 := GInt.mul p0c ud1
  let z2 := GInt.mul p0c u2d2
  let t1 : Int := Int.ofNat z1.im.natAbs
  let t2 : Int := if z1.re + z2.re > 0 then z1.re + z2.re else 0
  let e1 := cdiv (t1 * pt.du) (r * S)
  let e2 := cdiv (t2 * pt.du * pt.du) (2 * r * S * S)
  let (ok_d1, n_d1) := normUpperChecked ud1
  let (ok_d2, n_d2) := normUpperChecked u2d2
  let du2 := pt.du * pt.du
  let du3 := du2 * pt.du
  let du4 := du2 * du2
  let S2 := S * S
  let S3 := S2 * S
  let S4 := S2 * S2
  let e3 := cdiv (n_d1 * du4) (8 * S4)
  let e4 := cdiv (n_d2 * du3) (2 * S3) + cdiv (n_d2 * du4) (8 * S4)
  let e5 := cdiv (L3 * cd * du3) (6 * S3)
  let (ok2, ebox2, ecross2) := checkPerturbPt p0c r cd d2_cc L2_g2 hx2 hy2 r2_ub pt diskMode2
  let (ok3, ebox3, ecross3) := checkPerturbPt p0c r cd d3_cc L2_g3 hx3 hy3 r3_ub pt false
  let lb := (p0.normSq / r) - e1 - e2 - e3 - e4 - e5 - ebox2 - ecross2 - ebox3 - ecross3 - rem_unif * cd
  (0 < r) && (p0.normSq <= r * r) && (0 < cd) && ok_d1 && ok_d2 && ok2 && ok3 && ((target + 1) * cd <= lb)

/-- Universal exact-`Int` unit-circle + perturbation leaf checker!
    Requires `d2_cc` and `d3_cc` to be either `[]` or have the same length as `cc`. -/
def checkPolyCircle (cc d2_cc d3_cc : List GInt)
    (hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Int)
    (grid : List PythPt) (skipNear1 diskMode2 : Bool) : Bool :=
  let (okL3, L3) := computeL3 cc
  let (okL2_2, L2_g2) := computeL2 d2_cc
  let (okL2_3, L2_g3) := computeL2 d3_cc
  (0 <= hx2) && (0 <= hy2) && (0 <= r2_ub) && (0 <= hx3) && (0 <= hy3) && (0 <= r3_ub) &&
  (0 <= rem_unif) && (0 <= target) &&
  (d2_cc.isEmpty || d2_cc.length == cc.length) &&
  (d3_cc.isEmpty || d3_cc.length == cc.length) &&
  schurCohnList cc && okL3 && okL2_2 && okL2_3 &&
  grid.all (checkPolyCirclePt cc d2_cc d3_cc L3 L2_g2 L2_g3 hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target skipNear1 diskMode2)


def grid0 : List PythPt := [⟨1, 0, 1, 217983⟩, ⟨12, 5, 13, 217983⟩, ⟨21, 20, 29, 228980⟩, ⟨5, 12, 13, 228980⟩, ⟨0, 1, 1, 217983⟩, ⟨-5, 12, 13, 217983⟩, ⟨-20, 21, 29, 228980⟩, ⟨-12, 5, 13, 228980⟩, ⟨-1, 0, 1, 217983⟩, ⟨-12, -5, 13, 217983⟩, ⟨-21, -20, 29, 228980⟩, ⟨-5, -12, 13, 228980⟩, ⟨0, -1, 1, 217983⟩, ⟨5, -12, 13, 217983⟩, ⟨20, -21, 29, 228980⟩, ⟨12, -5, 13, 228980⟩]
def grid1 : List PythPt := [⟨1, 0, 1, 110599⟩, ⟨99, 20, 101, 110599⟩, ⟨12, 5, 13, 108451⟩, ⟨91, 60, 109, 110026⟩, ⟨120, 119, 169, 114652⟩, ⟨60, 91, 109, 114652⟩, ⟨5, 12, 13, 108451⟩, ⟨20, 99, 101, 110599⟩, ⟨0, 1, 1, 110599⟩, ⟨-20, 99, 101, 110599⟩, ⟨-5, 12, 13, 108451⟩, ⟨-60, 91, 109, 110026⟩, ⟨-119, 120, 169, 114652⟩, ⟨-91, 60, 109, 114652⟩, ⟨-12, 5, 13, 108451⟩, ⟨-99, 20, 101, 110599⟩, ⟨-1, 0, 1, 110599⟩, ⟨-99, -20, 101, 110599⟩, ⟨-12, -5, 13, 108451⟩, ⟨-91, -60, 109, 110026⟩, ⟨-120, -119, 169, 114652⟩, ⟨-60, -91, 109, 114652⟩, ⟨-5, -12, 13, 108451⟩, ⟨-20, -99, 101, 110599⟩, ⟨0, -1, 1, 110599⟩, ⟨20, -99, 101, 110599⟩, ⟨5, -12, 13, 108451⟩, ⟨60, -91, 109, 110026⟩, ⟨119, -120, 169, 114652⟩, ⟨91, -60, 109, 114652⟩, ⟨12, -5, 13, 108451⟩, ⟨99, -20, 101, 110599⟩]
def grid2 : List PythPt := [⟨1, 0, 1, 52870⟩, ⟨220, 21, 221, 57868⟩, ⟨99, 20, 101, 57868⟩, ⟨24, 7, 25, 61656⟩, ⟨12, 5, 13, 61656⟩, ⟨15, 8, 17, 56066⟩, ⟨240, 161, 289, 56066⟩, ⟨171, 140, 221, 52870⟩, ⟨120, 119, 169, 57515⟩, ⟨140, 171, 221, 57515⟩, ⟨161, 240, 289, 56066⟩, ⟨8, 15, 17, 56066⟩, ⟨5, 12, 13, 61656⟩, ⟨7, 24, 25, 61656⟩, ⟨20, 99, 101, 57868⟩, ⟨21, 220, 221, 57868⟩, ⟨0, 1, 1, 52870⟩, ⟨-21, 220, 221, 57868⟩, ⟨-20, 99, 101, 57868⟩, ⟨-7, 24, 25, 61656⟩, ⟨-5, 12, 13, 61656⟩, ⟨-8, 15, 17, 56066⟩, ⟨-161, 240, 289, 56066⟩, ⟨-140, 171, 221, 52870⟩, ⟨-119, 120, 169, 57515⟩, ⟨-171, 140, 221, 57515⟩, ⟨-240, 161, 289, 56066⟩, ⟨-15, 8, 17, 56066⟩, ⟨-12, 5, 13, 61656⟩, ⟨-24, 7, 25, 61656⟩, ⟨-99, 20, 101, 57868⟩, ⟨-220, 21, 221, 57868⟩, ⟨-1, 0, 1, 52870⟩, ⟨-220, -21, 221, 57868⟩, ⟨-99, -20, 101, 57868⟩, ⟨-24, -7, 25, 61656⟩, ⟨-12, -5, 13, 61656⟩, ⟨-15, -8, 17, 56066⟩, ⟨-240, -161, 289, 56066⟩, ⟨-171, -140, 221, 52870⟩, ⟨-120, -119, 169, 57515⟩, ⟨-140, -171, 221, 57515⟩, ⟨-161, -240, 289, 56066⟩, ⟨-8, -15, 17, 56066⟩, ⟨-5, -12, 13, 61656⟩, ⟨-7, -24, 25, 61656⟩, ⟨-20, -99, 101, 57868⟩, ⟨-21, -220, 221, 57868⟩, ⟨0, -1, 1, 52870⟩, ⟨21, -220, 221, 57868⟩, ⟨20, -99, 101, 57868⟩, ⟨7, -24, 25, 61656⟩, ⟨5, -12, 13, 61656⟩, ⟨8, -15, 17, 56066⟩, ⟨161, -240, 289, 56066⟩, ⟨140, -171, 221, 52870⟩, ⟨119, -120, 169, 57515⟩, ⟨171, -140, 221, 57515⟩, ⟨240, -161, 289, 56066⟩, ⟨15, -8, 17, 56066⟩, ⟨12, -5, 13, 61656⟩, ⟨24, -7, 25, 61656⟩, ⟨99, -20, 101, 57868⟩, ⟨220, -21, 221, 57868⟩]
def grid3 : List PythPt := [⟨1, 0, 1, 27103⟩, ⟨840, 41, 841, 28423⟩, ⟨399, 40, 401, 28423⟩, ⟨725, 108, 733, 28597⟩, ⟨99, 20, 101, 28597⟩, ⟨828, 205, 853, 28593⟩, ⟨713, 216, 745, 28593⟩, ⟨513, 184, 545, 28013⟩, ⟨12, 5, 13, 28013⟩, ⟨456, 217, 505, 27437⟩, ⟨15, 8, 17, 26885⟩, ⟨777, 464, 905, 29201⟩, ⟨240, 161, 289, 29241⟩, ⟨4, 3, 5, 29241⟩, ⟨171, 140, 221, 26841⟩, ⟨72, 65, 97, 27971⟩, ⟨697, 696, 985, 28768⟩, ⟨65, 72, 97, 28768⟩, ⟨140, 171, 221, 26841⟩, ⟨3, 4, 5, 29241⟩, ⟨161, 240, 289, 29241⟩, ⟨464, 777, 905, 29201⟩, ⟨8, 15, 17, 26885⟩, ⟨217, 456, 505, 27437⟩, ⟨5, 12, 13, 28013⟩, ⟨184, 513, 545, 28013⟩, ⟨216, 713, 745, 28593⟩, ⟨205, 828, 853, 28593⟩, ⟨20, 99, 101, 28597⟩, ⟨108, 725, 733, 28597⟩, ⟨40, 399, 401, 28423⟩, ⟨41, 840, 841, 28423⟩, ⟨0, 1, 1, 27103⟩, ⟨-41, 840, 841, 28423⟩, ⟨-40, 399, 401, 28423⟩, ⟨-108, 725, 733, 28597⟩, ⟨-20, 99, 101, 28597⟩, ⟨-205, 828, 853, 28593⟩, ⟨-216, 713, 745, 28593⟩, ⟨-184, 513, 545, 28013⟩, ⟨-5, 12, 13, 28013⟩, ⟨-217, 456, 505, 27437⟩, ⟨-8, 15, 17, 26885⟩, ⟨-464, 777, 905, 29201⟩, ⟨-161, 240, 289, 29241⟩, ⟨-3, 4, 5, 29241⟩, ⟨-140, 171, 221, 26841⟩, ⟨-65, 72, 97, 27971⟩, ⟨-696, 697, 985, 28768⟩, ⟨-72, 65, 97, 28768⟩, ⟨-171, 140, 221, 26841⟩, ⟨-4, 3, 5, 29241⟩, ⟨-240, 161, 289, 29241⟩, ⟨-777, 464, 905, 29201⟩, ⟨-15, 8, 17, 26885⟩, ⟨-456, 217, 505, 27437⟩, ⟨-12, 5, 13, 28013⟩, ⟨-513, 184, 545, 28013⟩, ⟨-713, 216, 745, 28593⟩, ⟨-828, 205, 853, 28593⟩, ⟨-99, 20, 101, 28597⟩, ⟨-725, 108, 733, 28597⟩, ⟨-399, 40, 401, 28423⟩, ⟨-840, 41, 841, 28423⟩, ⟨-1, 0, 1, 27103⟩, ⟨-840, -41, 841, 28423⟩, ⟨-399, -40, 401, 28423⟩, ⟨-725, -108, 733, 28597⟩, ⟨-99, -20, 101, 28597⟩, ⟨-828, -205, 853, 28593⟩, ⟨-713, -216, 745, 28593⟩, ⟨-513, -184, 545, 28013⟩, ⟨-12, -5, 13, 28013⟩, ⟨-456, -217, 505, 27437⟩, ⟨-15, -8, 17, 26885⟩, ⟨-777, -464, 905, 29201⟩, ⟨-240, -161, 289, 29241⟩, ⟨-4, -3, 5, 29241⟩, ⟨-171, -140, 221, 26841⟩, ⟨-72, -65, 97, 27971⟩, ⟨-697, -696, 985, 28768⟩, ⟨-65, -72, 97, 28768⟩, ⟨-140, -171, 221, 26841⟩, ⟨-3, -4, 5, 29241⟩, ⟨-161, -240, 289, 29241⟩, ⟨-464, -777, 905, 29201⟩, ⟨-8, -15, 17, 26885⟩, ⟨-217, -456, 505, 27437⟩, ⟨-5, -12, 13, 28013⟩, ⟨-184, -513, 545, 28013⟩, ⟨-216, -713, 745, 28593⟩, ⟨-205, -828, 853, 28593⟩, ⟨-20, -99, 101, 28597⟩, ⟨-108, -725, 733, 28597⟩, ⟨-40, -399, 401, 28423⟩, ⟨-41, -840, 841, 28423⟩, ⟨0, -1, 1, 27103⟩, ⟨41, -840, 841, 28423⟩, ⟨40, -399, 401, 28423⟩, ⟨108, -725, 733, 28597⟩, ⟨20, -99, 101, 28597⟩, ⟨205, -828, 853, 28593⟩, ⟨216, -713, 745, 28593⟩, ⟨184, -513, 545, 28013⟩, ⟨5, -12, 13, 28013⟩, ⟨217, -456, 505, 27437⟩, ⟨8, -15, 17, 26885⟩, ⟨464, -777, 905, 29201⟩, ⟨161, -240, 289, 29241⟩, ⟨3, -4, 5, 29241⟩, ⟨140, -171, 221, 26841⟩, ⟨65, -72, 97, 27971⟩, ⟨696, -697, 985, 28768⟩, ⟨72, -65, 97, 28768⟩, ⟨171, -140, 221, 26841⟩, ⟨4, -3, 5, 29241⟩, ⟨240, -161, 289, 29241⟩, ⟨777, -464, 905, 29201⟩, ⟨15, -8, 17, 26885⟩, ⟨456, -217, 505, 27437⟩, ⟨12, -5, 13, 28013⟩, ⟨513, -184, 545, 28013⟩, ⟨713, -216, 745, 28593⟩, ⟨828, -205, 853, 28593⟩, ⟨99, -20, 101, 28597⟩, ⟨725, -108, 733, 28597⟩, ⟨399, -40, 401, 28423⟩, ⟨840, -41, 841, 28423⟩]
def grid4 : List PythPt := [⟨1, 0, 1, 13723⟩, ⟨3280, 81, 3281, 13723⟩, ⟨840, 41, 841, 14044⟩, ⟨364, 27, 365, 14044⟩, ⟨1856, 183, 1865, 13473⟩, ⟨1196, 147, 1205, 14218⟩, ⟨725, 108, 733, 14218⟩, ⟨3339, 580, 3389, 13650⟩, ⟨2496, 497, 2545, 13765⟩, ⟨40, 9, 41, 13765⟩, ⟨2624, 657, 2705, 13681⟩, ⟨3220, 891, 3341, 13681⟩, ⟨713, 216, 745, 13643⟩, ⟨3055, 1008, 3217, 13646⟩, ⟨2728, 975, 2897, 13690⟩, ⟨1785, 688, 1913, 14953⟩, ⟨12, 5, 13, 14953⟩, ⟨2583, 1144, 2825, 13743⟩, ⟨1140, 539, 1261, 14355⟩, ⟨208, 105, 233, 14355⟩, ⟨15, 8, 17, 13723⟩, ⟨168, 95, 193, 13923⟩, ⟨1020, 611, 1189, 14123⟩, ⟨440, 279, 521, 14123⟩, ⟨2847, 1904, 3425, 13690⟩, ⟨756, 533, 925, 16345⟩, ⟨4, 3, 5, 16345⟩, ⟨1640, 1281, 2081, 12750⟩, ⟨171, 140, 221, 14019⟩, ⟨528, 455, 697, 14517⟩, ⟨1647, 1496, 2225, 14517⟩, ⟨21, 20, 29, 13154⟩, ⟨697, 696, 985, 13952⟩, ⟨20, 21, 29, 13952⟩, ⟨1496, 1647, 2225, 14517⟩, ⟨455, 528, 697, 14517⟩, ⟨140, 171, 221, 14019⟩, ⟨1281, 1640, 2081, 12750⟩, ⟨3, 4, 5, 16345⟩, ⟨533, 756, 925, 16345⟩, ⟨1904, 2847, 3425, 13690⟩, ⟨279, 440, 521, 14123⟩, ⟨611, 1020, 1189, 14123⟩, ⟨95, 168, 193, 13923⟩, ⟨8, 15, 17, 13723⟩, ⟨105, 208, 233, 14355⟩, ⟨539, 1140, 1261, 14355⟩, ⟨1144, 2583, 2825, 13743⟩, ⟨5, 12, 13, 14953⟩, ⟨688, 1785, 1913, 14953⟩, ⟨975, 2728, 2897, 13690⟩, ⟨1008, 3055, 3217, 13646⟩, ⟨216, 713, 745, 13643⟩, ⟨891, 3220, 3341, 13681⟩, ⟨657, 2624, 2705, 13681⟩, ⟨9, 40, 41, 13765⟩, ⟨497, 2496, 2545, 13765⟩, ⟨580, 3339, 3389, 13650⟩, ⟨108, 725, 733, 14218⟩, ⟨147, 1196, 1205, 14218⟩, ⟨183, 1856, 1865, 13473⟩, ⟨27, 364, 365, 14044⟩, ⟨41, 840, 841, 14044⟩, ⟨81, 3280, 3281, 13723⟩, ⟨0, 1, 1, 13723⟩, ⟨-81, 3280, 3281, 13723⟩, ⟨-41, 840, 841, 14044⟩, ⟨-27, 364, 365, 14044⟩, ⟨-183, 1856, 1865, 13473⟩, ⟨-147, 1196, 1205, 14218⟩, ⟨-108, 725, 733, 14218⟩, ⟨-580, 3339, 3389, 13650⟩, ⟨-497, 2496, 2545, 13765⟩, ⟨-9, 40, 41, 13765⟩, ⟨-657, 2624, 2705, 13681⟩, ⟨-891, 3220, 3341, 13681⟩, ⟨-216, 713, 745, 13643⟩, ⟨-1008, 3055, 3217, 13646⟩, ⟨-975, 2728, 2897, 13690⟩, ⟨-688, 1785, 1913, 14953⟩, ⟨-5, 12, 13, 14953⟩, ⟨-1144, 2583, 2825, 13743⟩, ⟨-539, 1140, 1261, 14355⟩, ⟨-105, 208, 233, 14355⟩, ⟨-8, 15, 17, 13723⟩, ⟨-95, 168, 193, 13923⟩, ⟨-611, 1020, 1189, 14123⟩, ⟨-279, 440, 521, 14123⟩, ⟨-1904, 2847, 3425, 13690⟩, ⟨-533, 756, 925, 16345⟩, ⟨-3, 4, 5, 16345⟩, ⟨-1281, 1640, 2081, 12750⟩, ⟨-140, 171, 221, 14019⟩, ⟨-455, 528, 697, 14517⟩, ⟨-1496, 1647, 2225, 14517⟩, ⟨-20, 21, 29, 13154⟩, ⟨-696, 697, 985, 13952⟩, ⟨-21, 20, 29, 13952⟩, ⟨-1647, 1496, 2225, 14517⟩, ⟨-528, 455, 697, 14517⟩, ⟨-171, 140, 221, 14019⟩, ⟨-1640, 1281, 2081, 12750⟩, ⟨-4, 3, 5, 16345⟩, ⟨-756, 533, 925, 16345⟩, ⟨-2847, 1904, 3425, 13690⟩, ⟨-440, 279, 521, 14123⟩, ⟨-1020, 611, 1189, 14123⟩, ⟨-168, 95, 193, 13923⟩, ⟨-15, 8, 17, 13723⟩, ⟨-208, 105, 233, 14355⟩, ⟨-1140, 539, 1261, 14355⟩, ⟨-2583, 1144, 2825, 13743⟩, ⟨-12, 5, 13, 14953⟩, ⟨-1785, 688, 1913, 14953⟩, ⟨-2728, 975, 2897, 13690⟩, ⟨-3055, 1008, 3217, 13646⟩, ⟨-713, 216, 745, 13643⟩, ⟨-3220, 891, 3341, 13681⟩, ⟨-2624, 657, 2705, 13681⟩, ⟨-40, 9, 41, 13765⟩, ⟨-2496, 497, 2545, 13765⟩, ⟨-3339, 580, 3389, 13650⟩, ⟨-725, 108, 733, 14218⟩, ⟨-1196, 147, 1205, 14218⟩, ⟨-1856, 183, 1865, 13473⟩, ⟨-364, 27, 365, 14044⟩, ⟨-840, 41, 841, 14044⟩, ⟨-3280, 81, 3281, 13723⟩, ⟨-1, 0, 1, 13723⟩, ⟨-3280, -81, 3281, 13723⟩, ⟨-840, -41, 841, 14044⟩, ⟨-364, -27, 365, 14044⟩, ⟨-1856, -183, 1865, 13473⟩, ⟨-1196, -147, 1205, 14218⟩, ⟨-725, -108, 733, 14218⟩, ⟨-3339, -580, 3389, 13650⟩, ⟨-2496, -497, 2545, 13765⟩, ⟨-40, -9, 41, 13765⟩, ⟨-2624, -657, 2705, 13681⟩, ⟨-3220, -891, 3341, 13681⟩, ⟨-713, -216, 745, 13643⟩, ⟨-3055, -1008, 3217, 13646⟩, ⟨-2728, -975, 2897, 13690⟩, ⟨-1785, -688, 1913, 14953⟩, ⟨-12, -5, 13, 14953⟩, ⟨-2583, -1144, 2825, 13743⟩, ⟨-1140, -539, 1261, 14355⟩, ⟨-208, -105, 233, 14355⟩, ⟨-15, -8, 17, 13723⟩, ⟨-168, -95, 193, 13923⟩, ⟨-1020, -611, 1189, 14123⟩, ⟨-440, -279, 521, 14123⟩, ⟨-2847, -1904, 3425, 13690⟩, ⟨-756, -533, 925, 16345⟩, ⟨-4, -3, 5, 16345⟩, ⟨-1640, -1281, 2081, 12750⟩, ⟨-171, -140, 221, 14019⟩, ⟨-528, -455, 697, 14517⟩, ⟨-1647, -1496, 2225, 14517⟩, ⟨-21, -20, 29, 13154⟩, ⟨-697, -696, 985, 13952⟩, ⟨-20, -21, 29, 13952⟩, ⟨-1496, -1647, 2225, 14517⟩, ⟨-455, -528, 697, 14517⟩, ⟨-140, -171, 221, 14019⟩, ⟨-1281, -1640, 2081, 12750⟩, ⟨-3, -4, 5, 16345⟩, ⟨-533, -756, 925, 16345⟩, ⟨-1904, -2847, 3425, 13690⟩, ⟨-279, -440, 521, 14123⟩, ⟨-611, -1020, 1189, 14123⟩, ⟨-95, -168, 193, 13923⟩, ⟨-8, -15, 17, 13723⟩, ⟨-105, -208, 233, 14355⟩, ⟨-539, -1140, 1261, 14355⟩, ⟨-1144, -2583, 2825, 13743⟩, ⟨-5, -12, 13, 14953⟩, ⟨-688, -1785, 1913, 14953⟩, ⟨-975, -2728, 2897, 13690⟩, ⟨-1008, -3055, 3217, 13646⟩, ⟨-216, -713, 745, 13643⟩, ⟨-891, -3220, 3341, 13681⟩, ⟨-657, -2624, 2705, 13681⟩, ⟨-9, -40, 41, 13765⟩, ⟨-497, -2496, 2545, 13765⟩, ⟨-580, -3339, 3389, 13650⟩, ⟨-108, -725, 733, 14218⟩, ⟨-147, -1196, 1205, 14218⟩, ⟨-183, -1856, 1865, 13473⟩, ⟨-27, -364, 365, 14044⟩, ⟨-41, -840, 841, 14044⟩, ⟨-81, -3280, 3281, 13723⟩, ⟨0, -1, 1, 13723⟩, ⟨81, -3280, 3281, 13723⟩, ⟨41, -840, 841, 14044⟩, ⟨27, -364, 365, 14044⟩, ⟨183, -1856, 1865, 13473⟩, ⟨147, -1196, 1205, 14218⟩, ⟨108, -725, 733, 14218⟩, ⟨580, -3339, 3389, 13650⟩, ⟨497, -2496, 2545, 13765⟩, ⟨9, -40, 41, 13765⟩, ⟨657, -2624, 2705, 13681⟩, ⟨891, -3220, 3341, 13681⟩, ⟨216, -713, 745, 13643⟩, ⟨1008, -3055, 3217, 13646⟩, ⟨975, -2728, 2897, 13690⟩, ⟨688, -1785, 1913, 14953⟩, ⟨5, -12, 13, 14953⟩, ⟨1144, -2583, 2825, 13743⟩, ⟨539, -1140, 1261, 14355⟩, ⟨105, -208, 233, 14355⟩, ⟨8, -15, 17, 13723⟩, ⟨95, -168, 193, 13923⟩, ⟨611, -1020, 1189, 14123⟩, ⟨279, -440, 521, 14123⟩, ⟨1904, -2847, 3425, 13690⟩, ⟨533, -756, 925, 16345⟩, ⟨3, -4, 5, 16345⟩, ⟨1281, -1640, 2081, 12750⟩, ⟨140, -171, 221, 14019⟩, ⟨455, -528, 697, 14517⟩, ⟨1496, -1647, 2225, 14517⟩, ⟨20, -21, 29, 13154⟩, ⟨696, -697, 985, 13952⟩, ⟨21, -20, 29, 13952⟩, ⟨1647, -1496, 2225, 14517⟩, ⟨528, -455, 697, 14517⟩, ⟨171, -140, 221, 14019⟩, ⟨1640, -1281, 2081, 12750⟩, ⟨4, -3, 5, 16345⟩, ⟨756, -533, 925, 16345⟩, ⟨2847, -1904, 3425, 13690⟩, ⟨440, -279, 521, 14123⟩, ⟨1020, -611, 1189, 14123⟩, ⟨168, -95, 193, 13923⟩, ⟨15, -8, 17, 13723⟩, ⟨208, -105, 233, 14355⟩, ⟨1140, -539, 1261, 14355⟩, ⟨2583, -1144, 2825, 13743⟩, ⟨12, -5, 13, 14953⟩, ⟨1785, -688, 1913, 14953⟩, ⟨2728, -975, 2897, 13690⟩, ⟨3055, -1008, 3217, 13646⟩, ⟨713, -216, 745, 13643⟩, ⟨3220, -891, 3341, 13681⟩, ⟨2624, -657, 2705, 13681⟩, ⟨40, -9, 41, 13765⟩, ⟨2496, -497, 2545, 13765⟩, ⟨3339, -580, 3389, 13650⟩, ⟨725, -108, 733, 14218⟩, ⟨1196, -147, 1205, 14218⟩, ⟨1856, -183, 1865, 13473⟩, ⟨364, -27, 365, 14044⟩, ⟨840, -41, 841, 14044⟩, ⟨3280, -81, 3281, 13723⟩]
def getGrid : Nat → List PythPt
  | 0 => grid0
  | 1 => grid1
  | 2 => grid2
  | 3 => grid3
  | _ => grid4


-- ============================================================================
-- PART 1: EXACT INTEGER GEOMETRY & FIXED-POINT ARITHMETIC
-- ============================================================================

def boxRminSq (x y hx hy : Int) : Int :=
  let mx := if x - hx <= 0 && 0 <= x + hx then 0
            else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  let my := if y - hy <= 0 && 0 <= y + hy then 0
            else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  mx * mx + my * my

def boxRmaxSq (x y hx hy : Int) : Int :=
  let mx := max (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  let my := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  min (S * S) (mx * mx + my * my)

def boxInsideCplus (x y hx hy : Int) : Bool :=
  (442368 <= y - hy) && (-901120 <= x - hx) && (x + hx <= 933888) &&
  ((x + hx) - (y - hy) <= 409600) && (-(x - hx) - (y - hy) <= 311296)

def boxOutsideCplus (x y hx hy : Int) : Bool :=
  (y + hy < 442368) || (x + hx < -901120) || (933888 < x - hx) ||
  (409600 < (x - hx) - (y + hy)) || (311296 < -(x + hx) - (y + hy)) ||
  (S * S < boxRminSq x y hx hy)

def boxOutsideCminus (x y hx hy : Int) : Bool :=
  boxOutsideCplus x (-y) hx hy

/-- Self-checked 3-step Newton lower bound on `sqrt(boxRminSq x y hx hy)`. -/
def rminLbChecked (x y hx hy : Int) : Bool × Int :=
  let mx := if x - hx <= 0 && 0 <= x + hx then 0
            else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  let my := if y - hy <= 0 && 0 <= y + hy then 0
            else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  let n := mx * mx + my * my
  if n <= 0 then (true, 0)
  else
    let x0 := mx + my
    if x0 <= 0 then (false, 0)
    else
      let x1 := (x0 + n / x0) / 2
      let x2 := if x1 <= 0 then 1 else (x1 + n / x1) / 2
      let x3 := if x2 <= 0 then 1 else (x2 + n / x2) / 2
      let r := if x3 * x3 > n then (if (x3 - 1) * (x3 - 1) > n then x3 - 2 else x3 - 1) else x3
      (0 <= r && r * r <= n, r)

def fpMul (x y : GInt) : GInt :=
  ⟨(x.re * y.re - x.im * y.im) / S, (x.re * y.im + x.im * y.re) / S⟩

def fpRealPow (r : Int) : Nat → Int × Int
  | 0 => (S, 0)
  | 1 => (r, 0)
  | k + 1 =>
    let (cur, err) := fpRealPow r k
    ((cur * r) / S, cdiv (err * r) S + 1)

def fpPowChecked (x : GInt) : Nat → Bool × GInt × Int
  | 0 => (true, ⟨S, 0⟩, 0)
  | 1 => (true, x, 0)
  | k + 1 =>
    let (okX, xUb) := normUpperChecked x
    let (okPrev, cur, err) := fpPowChecked x k
    (okX && okPrev, fpMul cur x, cdiv (err * xUb) S + 2)

def approxInvChecked (c : GInt) : Bool × GInt × Int :=
  let nsq := c.normSq
  if nsq <= 0 then (false, ⟨0, 0⟩, 0)
  else
    let z0 : GInt := ⟨(c.re * S * S) / nsq, (-c.im * S * S) / nsq⟩
    let prod := GInt.mul c z0
    let (okE, nE) := normUpperChecked ⟨S * S - prod.re, -prod.im⟩
    (okE, z0, cdiv nE S)

-- ============================================================================
-- PART 2: COMPUTABLE STAGE CHECKERS & INDUCTIVE CERTIFICATE TREES
-- ============================================================================

def H8A : Nat → Int
  | 0 => 420 | 1 => -700 | 2 => 700 | 3 => -420 | 4 => 140 | 5 => -20 | _ => 0

def H8B : Nat → Int
  | 0 => -140 | 1 => 350 | 2 => -420 | 3 => 280 | 4 => -100 | 5 => 15 | _ => 0

def h8BList : List GInt :=
  [⟨-140 * S, 0⟩, ⟨350 * S, 0⟩, ⟨-420 * S, 0⟩, ⟨280 * S, 0⟩, ⟨-100 * S, 0⟩, ⟨15 * S, 0⟩]

def h8CenterList (x y : Int) : List GInt :=
  [⟨420 * S - 140 * x, -140 * y⟩,
   ⟨-700 * S + 350 * x, 350 * y⟩,
   ⟨700 * S - 420 * x, -420 * y⟩,
   ⟨-420 * S + 280 * x, 280 * y⟩,
   ⟨140 * S - 100 * x, -100 * y⟩,
   ⟨-20 * S + 15 * x, 15 * y⟩]

/-- Stage 0 outer circle on the single box `x ∈ [15/16, 1], y ∈ [0, 1/16]` (`Grid 3`). -/
def checkStage0Box : Bool :=
  let x0 : Int := 1015808  -- 31 * S / 32
  let y0 : Int := 32768    -- S / 32
  let hx : Int := 32768
  let hy : Int := 32768
  let (okR, rUb) := normUpperChecked ⟨hx, hy⟩
  okR && checkPolyCircle (h8CenterList x0 y0) h8BList [] hx hy rUb 0 0 0 0 (105 * S) grid3 true false

/-- Stage 0 exact `a = 1` outer circle (`Grid 2`). -/
def checkStage0A1 : Bool :=
  checkPolyCircle (h8CenterList S 0) [] [] 0 0 0 0 0 0 0 (105 * S) grid2 true false

/-- Stage 1b (`‖w_k‖ ≤ 183 / 200`, `Grid 3`): exact integer rounding of `G_8((183/200) u)`. -/
def stage1bList : List GInt :=
  [⟨440401920, 0⟩, ⟨-805935514, 0⟩, ⟨921788744, 0⟩, ⟨-674749360, 0⟩,
   ⟨308697832, 0⟩, ⟨-80702433, 0⟩, ⟨9230341, 0⟩]

def checkStage1b : Bool :=
  checkPolyCircle stage1bList [] [] 0 0 0 0 0 0 7 (105 * S) grid3 false false

/-- Double-crit (`w_1 = w_2 = 1, w_3 ∈ C_+`) 2D tree checker. -/
inductive Box2DTree
  | leaf (g : Nat)
  | splitX (lo hi : Box2DTree)
  | splitY (lo hi : Box2DTree)

def dcCenterList (x y : Int) : List GInt :=
  [⟨280 * S - 70 * x, -70 * y⟩,
   ⟨-280 * S + 112 * x, 112 * y⟩,
   ⟨168 * S - 84 * x, -84 * y⟩,
   ⟨-56 * S + 32 * x, 32 * y⟩,
   ⟨8 * S - 5 * x, -5 * y⟩]

def dcDerivList : List GInt :=
  [⟨-70 * S, 0⟩, ⟨112 * S, 0⟩, ⟨-84 * S, 0⟩, ⟨32 * S, 0⟩, ⟨-5 * S, 0⟩]

def checkDoubleCritTree (x y hx hy : Int) : Box2DTree → Bool
  | .leaf g =>
    let (okR, rUb) := normUpperChecked ⟨hx, hy⟩
    okR && 0 <= hx && 0 <= hy &&
    checkPolyCircle (dcCenterList x y) dcDerivList [] hx hy rUb 0 0 0 0 (105 * S) (getGrid g) false false
  | .splitX lo hi =>
    let nh := hx / 2
    0 < hx && 2 * nh == hx &&
    checkDoubleCritTree (x - nh) y nh hy lo && checkDoubleCritTree (x + nh) y nh hy hi
  | .splitY lo hi =>
    let nh := hy / 2
    0 < hy && 2 * nh == hy &&
    checkDoubleCritTree x (y - nh) hx nh lo && checkDoubleCritTree x (y + nh) hx nh hi

/-- Stage 1c (`a ∈ D \ C_+`, `Im(a) ≥ 0`, `‖a - 1‖ > 1/20`) 2D tree checker. -/
inductive Stage1cTree
  | outDisk
  | inCplus
  | inBall
  | leaf (g : Nat)
  | splitX (lo hi : Stage1cTree)
  | splitY (lo hi : Stage1cTree)

def checkStage1cTree (x y hx hy : Int) : Stage1cTree → Bool
  | .outDisk => 0 <= hx && 0 <= hy && S * S < boxRminSq x y hx hy
  | .inCplus => 0 <= hx && 0 <= hy && boxInsideCplus x y hx hy
  | .inBall =>
    let mdx := max (Int.ofNat (x - hx - S).natAbs) (Int.ofNat (x + hx - S).natAbs)
    let mdy := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
    0 <= hx && 0 <= hy && 400 * (mdx * mdx + mdy * mdy) <= S * S
  | .leaf g =>
    let (okR, rUb) := normUpperChecked ⟨hx, hy⟩
    okR && 0 <= hx && 0 <= hy &&
    checkPolyCircle (h8CenterList x y) h8BList [] hx hy rUb 0 0 0 0 (105 * S) (getGrid g) false false
  | .splitX lo hi =>
    let nh := hx / 2
    0 < hx && 2 * nh == hx &&
    checkStage1cTree (x - nh) y nh hy lo && checkStage1cTree (x + nh) y nh hy hi
  | .splitY lo hi =>
    let nh := hy / 2
    0 < hy && 2 * nh == hy &&
    checkStage1cTree x (y - nh) hx nh lo && checkStage1cTree x (y + nh) hx nh hi

/-- Two-variable GWS leaf builder (`P1` and `P2` / `P3`) matching Python bit-for-bit! -/
def A0C : Nat → Int | 0 => 420 | 1 => -560 | 2 => 420 | 3 => -168 | 4 => 28 | _ => 0
def A1C : Nat → Int | 0 => -140 | 1 => 280 | 2 => -252 | 3 => 112 | 4 => -20 | _ => 0
def A2C : Nat → Int | 0 => 70 | 1 => -168 | 2 => 168 | 3 => -80 | 4 => 15 | _ => 0

def combInt : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => combInt n k + combInt n (k + 1)

def buildP1Coeff (k : Nat) (c2 c3 : GInt) (s p : GInt) (R3 r2_ub r3_ub : Int) :
    Bool × GInt × GInt × GInt × Int :=
  let (rk, rk_err) := fpRealPow R3 k
  let a0 := A0C k; let a1 := A1C k; let a2 := A2C k
  let ck0 := GInt.add (GInt.add ⟨a0 * S, 0⟩ (GInt.scale a1 s)) (GInt.scale a2 p)
  let ck0_err : Int := Int.ofNat a2.natAbs * 2
  let ck : GInt := ⟨(ck0.re * rk) / S, (ck0.im * rk) / S⟩
  let (ok_ck0, n_ck0) := normUpperChecked ck0
  let rem1 := cdiv (ck0_err * (rk + rk_err) + n_ck0 * rk_err) S + 2
  let g2_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c3)
  let g2 : GInt := ⟨(g2_0.re * rk) / S, (g2_0.im * rk) / S⟩
  let (ok_g2, n_g2) := normUpperChecked g2_0
  let g2_err := cdiv (n_g2 * rk_err) S + 2
  let rem2 := cdiv (g2_err * r2_ub) S
  let g3_0 := GInt.add ⟨a1 * S, 0⟩ (GInt.scale a2 c2)
  let g3 : GInt := ⟨(g3_0.re * rk) / S, (g3_0.im * rk) / S⟩
  let (ok_g3, n_g3) := normUpperChecked g3_0
  let g3_err := cdiv (n_g3 * rk_err) S + 2
  let rem3 := cdiv (g3_err * r3_ub) S
  let rem4 := cdiv (Int.ofNat a2.natAbs * (rk + rk_err) * r2_ub * r3_ub) (S * S)
  (ok_ck0 && ok_g2 && ok_g3, ck, g2, g3, rem1 + rem2 + rem3 + rem4)

def buildP1Int (c2 c3 : GInt) (R3 r2_ub r3_ub : Int) :
    Bool × List GInt × List GInt × List GInt × Int :=
  let s := GInt.add c2 c3
  let p := fpMul c2 c3
  let (ok0, c0, d20, d30, r0) := buildP1Coeff 0 c2 c3 s p R3 r2_ub r3_ub
  let (ok1, c1, d21, d31, r1) := buildP1Coeff 1 c2 c3 s p R3 r2_ub r3_ub
  let (ok2, c2k, d22, d32, r2) := buildP1Coeff 2 c2 c3 s p R3 r2_ub r3_ub
  let (ok3, c3k, d23, d33, r3) := buildP1Coeff 3 c2 c3 s p R3 r2_ub r3_ub
  let (ok4, c4, d24, d34, r4) := buildP1Coeff 4 c2 c3 s p R3 r2_ub r3_ub
  (ok0 && ok1 && ok2 && ok3 && ok4,
   [c0, c1, c2k, c3k, c4], [d20, d21, d22, d23, d24], [d30, d31, d32, d33, d34],
   r0 + r1 + r2 + r3 + r4)

/-- Compute Taylor `(t_j, t_err_j, b_j, b_err_j)` for degree `k` in `Q2` around `(z0, c3)`. -/
def buildP2Term (k j : Nat) (c3 c3p1 : GInt) (c3_ub c3p1_ub : Int) (zp : Nat → GInt × Int) :
    GInt × Int × GInt × Int :=
  let a0 := A0C k; let a1 := A1C k; let a2 := A2C k
  let (tv0, te0) :=
    if j <= k then
      let (zv, ze) := zp (k - j)
      let w := a0 * combInt k j
      (GInt.scale w zv, Int.ofNat w.natAbs * ze)
    else (⟨0, 0⟩, 0)
  let (tv1, te1, bv1, be1) :=
    if j <= k + 1 then
      let (zv, ze) := zp (k + 1 - j)
      let w := a1 * combInt (k + 1) j
      let p1 := fpMul c3p1 zv
      (GInt.add tv0 (GInt.scale w p1), te0 + Int.ofNat w.natAbs * (cdiv (c3p1_ub * ze) S + 2),
       GInt.scale w zv, Int.ofNat w.natAbs * ze)
    else (tv0, te0, ⟨0, 0⟩, 0)
  let (tv2, te2, bv2, be2) :=
    if j <= k + 2 then
      let (zv, ze) := zp (k + 2 - j)
      let w := a2 * combInt (k + 2) j
      let p2 := fpMul c3 zv
      (GInt.add tv1 (GInt.scale w p2), te1 + Int.ofNat w.natAbs * (cdiv (c3_ub * ze) S + 2),
       GInt.add bv1 (GInt.scale w zv), be1 + Int.ofNat w.natAbs * ze)
    else (tv1, te1, bv1, be1)
  (tv2, te2, bv2, be2)

def buildP2Coeff (k : Nat) (c3 c3p1 z0_sq : GInt) (c3_ub c3p1_ub z0_sq_ub z0_sq_err : Int)
    (zp : Nat → GInt × Int) (dzp : Nat → Int) (R3 r2_ub r3_ub dz_quad : Int) :
    Bool × GInt × GInt × GInt × Int :=
  let (rk, rk_err) := fpRealPow R3 k
  let rk_ub := rk + rk_err
  let (t0, te0, b0, be0) := buildP2Term k 0 c3 c3p1 c3_ub c3p1_ub zp
  let (t1, te1, b1, be1) := buildP2Term k 1 c3 c3p1 c3_ub c3p1_ub zp
  let ck : GInt := ⟨(t0.re * rk) / S, (t0.im * rk) / S⟩
  let (ok_t0, n_t0) := normUpperChecked t0
  let rem0 := cdiv (te0 * rk_ub + n_t0 * rk_err) S + 2
  let t1z2 := fpMul (GInt.scale (-1) t1) z0_sq
  let (ok_t1, n_t1) := normUpperChecked t1
  let t1z2_err := cdiv (te1 * z0_sq_ub + (n_t1 + te1) * z0_sq_err) S + 2
  let g2 : GInt := ⟨(t1z2.re * rk) / S, (t1z2.im * rk) / S⟩
  let (ok_g2, n_g2) := normUpperChecked t1z2
  let g2_err := cdiv (t1z2_err * rk_ub + n_g2 * rk_err) S + 2
  let rem2 := cdiv (g2_err * r2_ub) S
  let g3 : GInt := ⟨(b0.re * rk) / S, (b0.im * rk) / S⟩
  let (ok_b0, n_b0) := normUpperChecked b0
  let g3_err := cdiv (be0 * rk_ub + n_b0 * rk_err) S + 2
  let rem3 := cdiv (g3_err * r3_ub) S
  -- Sum higher-order Taylor remainder over j = 1..k+2
  let rec sumRem (j : Nat) (okAcc : Bool) (remAcc : Int) : Bool × Int :=
    match j with
    | 0 => (okAcc, remAcc)
    | j' + 1 =>
      let (tj, tej, bj, bej) := buildP2Term k j c3 c3p1 c3_ub c3p1_ub zp
      let (ok_tj, n_tj) := normUpperChecked tj
      let (ok_bj, n_bj) := normUpperChecked bj
      let addT := if 2 <= j then cdiv ((n_tj + tej) * dzp j) S else 0
      let addB := cdiv ((n_bj + bej) * r3_ub * dzp j) (S * S)
      sumRem j' (okAcc && ok_tj && ok_bj) (remAcc + addT + addB)
  let (ok_rem, rem_hi) := sumRem (k + 2) true (cdiv ((n_t1 + te1) * dz_quad) S)
  let rem_k := cdiv (rem_hi * rk_ub) S
  (ok_t0 && ok_t1 && ok_g2 && ok_b0 && ok_rem, ck, g2, g3, rem0 + rem2 + rem3 + rem_k)

def buildP2Int (c2 c3 : GInt) (R3 r2_ub r3_ub r2_min : Int) :
    Bool × List GInt × List GInt × List GInt × Int :=
  let (ok_inv, z0, eta_ub) := approxInvChecked c2
  let (ok_z0, z0_ub) := normUpperChecked z0
  let xi_ub := eta_ub + cdiv (r2_ub * z0_ub) S
  let dz_max := cdiv (xi_ub * S) r2_min
  let dz_quad := cdiv (eta_ub * z0_ub) S + cdiv (xi_ub * xi_ub) r2_min
  let (ok_p2, z2, z2e) := fpPowChecked z0 2
  let (ok_p3, z3, z3e) := fpPowChecked z0 3
  let (ok_p4, z4, z4e) := fpPowChecked z0 4
  let (ok_p5, z5, z5e) := fpPowChecked z0 5
  let (ok_p6, z6, z6e) := fpPowChecked z0 6
  let zp : Nat → GInt × Int
    | 0 => (⟨S, 0⟩, 0) | 1 => (z0, 0) | 2 => (z2, z2e) | 3 => (z3, z3e)
    | 4 => (z4, z4e) | 5 => (z5, z5e) | _ => (z6, z6e)
  let dz1 := dz_max
  let dz2 := cdiv (dz1 * dz_max) S
  let dz3 := cdiv (dz2 * dz_max) S
  let dz4 := cdiv (dz3 * dz_max) S
  let dz5 := cdiv (dz4 * dz_max) S
  let dz6 := cdiv (dz5 * dz_max) S
  let dzp : Nat → Int
    | 0 => S | 1 => dz1 | 2 => dz2 | 3 => dz3 | 4 => dz4 | 5 => dz5 | _ => dz6
  let c3p1 := GInt.add ⟨S, 0⟩ c3
  let (ok_c3, c3_ub) := normUpperChecked c3
  let (ok_c3p1, c3p1_ub) := normUpperChecked c3p1
  let (ok_z2u, z2_ub) := normUpperChecked z2
  let (ok0, k0, d20, d30, r0) := buildP2Coeff 0 c3 c3p1 z2 c3_ub c3p1_ub z2_ub z2e zp dzp R3 r2_ub r3_ub dz_quad
  let (ok1, k1, d21, d31, r1) := buildP2Coeff 1 c3 c3p1 z2 c3_ub c3p1_ub z2_ub z2e zp dzp R3 r2_ub r3_ub dz_quad
  let (ok2, k2, d22, d32, r2) := buildP2Coeff 2 c3 c3p1 z2 c3_ub c3p1_ub z2_ub z2e zp dzp R3 r2_ub r3_ub dz_quad
  let (ok3, k3, d23, d33, r3) := buildP2Coeff 3 c3 c3p1 z2 c3_ub c3p1_ub z2_ub z2e zp dzp R3 r2_ub r3_ub dz_quad
  let (ok4, k4, d24, d34, r4) := buildP2Coeff 4 c3 c3p1 z2 c3_ub c3p1_ub z2_ub z2e zp dzp R3 r2_ub r3_ub dz_quad
  let allOk := (0 < r2_min) && ok_inv && ok_z0 && ok_p2 && ok_p3 && ok_p4 && ok_p5 && ok_p6 &&
               ok_c3 && ok_c3p1 && ok_z2u && ok0 && ok1 && ok2 && ok3 && ok4
  (allOk, [k0, k1, k2, k3, k4], [d20, d21, d22, d23, d24], [d30, d31, d32, d33, d34],
   r0 + r1 + r2 + r3 + r4)

def addScaledList (a : GInt) : List GInt → List GInt → List GInt
  | x :: xs, y :: ys => GInt.add x (GInt.mul a y) :: addScaledList a xs ys
  | _, _ => []

def checkTwoVarLeaf (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int) (a1 a2 a3 : GInt) (gidx : Nat) : Bool :=
  let c2 : GInt := ⟨x2, y2⟩
  let c3 : GInt := ⟨x3, y3⟩
  let mx3 := max (Int.ofNat (x3 - hx3).natAbs) (Int.ofNat (x3 + hx3).natAbs)
  let my3 := max (Int.ofNat (y3 - hy3).natAbs) (Int.ofNat (y3 + hy3).natAbs)
  let (okR3, nR3) := normUpperChecked ⟨mx3, my3⟩
  let R3 := min S nR3
  let (ok_r2, r2_ub) := normUpperChecked ⟨hx2, hy2⟩
  let (ok_r3, r3_ub) := normUpperChecked ⟨hx3, hy3⟩
  let (ok_m2, r2_min) := rminLbChecked x2 y2 hx2 hy2
  let (ok_m3, r3_min) := rminLbChecked x3 y3 hx3 hy3
  let z5 : List GInt := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  let (ok1, cc1, d21, d31, rem1) :=
    if a1 == ⟨0, 0⟩ then (true, z5, z5, z5, 0)
    else
      let (okP, c1, g2, g3, rm) := buildP1Int c2 c3 R3 r2_ub r3_ub
      let (okA, a1_ub) := normUpperChecked a1
      (okP && okA, addScaledList a1 z5 c1, addScaledList a1 z5 g2, addScaledList a1 z5 g3, a1_ub * rm)
  let (ok2, cc2, d22, d32, rem2) :=
    if a2 == ⟨0, 0⟩ then (true, cc1, d21, d31, rem1)
    else if r2_min < S / 3 then (false, cc1, d21, d31, rem1)
    else
      let (okP, c2p, g2, g3, rm) := buildP2Int c2 c3 R3 r2_ub r3_ub r2_min
      let (okA, a2_ub) := normUpperChecked a2
      (okP && okA, addScaledList a2 cc1 c2p, addScaledList a2 d21 g2, addScaledList a2 d31 g3, rem1 + a2_ub * rm)
  let (ok3, cc3, d23, d33, rem3) :=
    if a3 == ⟨0, 0⟩ then (true, cc2, d22, d32, rem2)
    else if r3_min < S / 3 then (false, cc2, d22, d32, rem2)
    else
      let (okP, c3p, g3, g2, rm) := buildP2Int c3 c2 R3 r3_ub r2_ub r3_min
      let (okA, a3_ub) := normUpperChecked a3
      (okP && okA, addScaledList a3 cc2 c3p, addScaledList a3 d22 g2, addScaledList a3 d32 g3, rem2 + a3_ub * rm)
  let (okS1, a1S) := normUpperChecked ⟨a1.re * S, a1.im * S⟩
  let (okS2, a2S) := normUpperChecked ⟨a2.re * S, a2.im * S⟩
  let (okS3, a3S) := normUpperChecked ⟨a3.re * S, a3.im * S⟩
  let target := 105 * (a1S + a2S + a3S)
  0 <= hx2 && 0 <= hy2 && 0 <= hx3 && 0 <= hy3 && 0 < R3 &&
  okR3 && ok_r2 && ok_r3 && ok_m2 && ok_m3 && ok1 && ok2 && ok3 && okS1 && okS2 && okS3 &&
  checkPolyCircle cc3 d23 d33 hx2 hy2 r2_ub hx3 hy3 r3_ub rem3 target (getGrid gidx) false false

inductive TwoVarTree
  | outC2
  | outC3
  | ordCut
  | r1bCut
  | leaf (a1 a2 a3 : GInt) (g : Nat)
  | splitX2 (lo hi : TwoVarTree)
  | splitY2 (lo hi : TwoVarTree)
  | splitX3 (lo hi : TwoVarTree)
  | splitY3 (lo hi : TwoVarTree)

def checkTwoVarTree (x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int) (negY3 : Bool) : TwoVarTree → Bool
  | .outC2 => 0 <= hx2 && 0 <= hy2 && boxOutsideCplus x2 y2 hx2 hy2
  | .outC3 => 0 <= hx3 && 0 <= hy3 &&
      (if negY3 then boxOutsideCminus x3 y3 hx3 hy3 else boxOutsideCplus x3 y3 hx3 hy3)
  | .ordCut => 0 <= hx2 && 0 <= hy2 && 0 <= hx3 && 0 <= hy3 &&
      boxRmaxSq x2 y2 hx2 hy2 < boxRminSq x3 y3 hx3 hy3
  | .r1bCut => 0 <= hx2 && 0 <= hy2 && 40000 * boxRmaxSq x2 y2 hx2 hy2 <= 33489 * S * S
  | .leaf a1 a2 a3 g => checkTwoVarLeaf x2 y2 hx2 hy2 x3 y3 hx3 hy3 a1 a2 a3 g
  | .splitX2 lo hi =>
    let nh := hx2 / 2
    0 < hx2 && 2 * nh == hx2 &&
    checkTwoVarTree (x2 - nh) y2 nh hy2 x3 y3 hx3 hy3 negY3 lo &&
    checkTwoVarTree (x2 + nh) y2 nh hy2 x3 y3 hx3 hy3 negY3 hi
  | .splitY2 lo hi =>
    let nh := hy2 / 2
    0 < hy2 && 2 * nh == hy2 &&
    checkTwoVarTree x2 (y2 - nh) hx2 nh x3 y3 hx3 hy3 negY3 lo &&
    checkTwoVarTree x2 (y2 + nh) hx2 nh x3 y3 hx3 hy3 negY3 hi
  | .splitX3 lo hi =>
    let nh := hx3 / 2
    0 < hx3 && 2 * nh == hx3 &&
    checkTwoVarTree x2 y2 hx2 hy2 (x3 - nh) y3 nh hy3 negY3 lo &&
    checkTwoVarTree x2 y2 hx2 hy2 (x3 + nh) y3 nh hy3 negY3 hi
  | .splitY3 lo hi =>
    let nh := hy3 / 2
    0 < hy3 && 2 * nh == hy3 &&
    checkTwoVarTree x2 y2 hx2 hy2 x3 (y3 - nh) hx3 nh negY3 lo &&
    checkTwoVarTree x2 y2 hx2 hy2 x3 (y3 + nh) hx3 nh negY3 hi


theorem combine_s1c_splitX {x y hx hy : Int} {lo hi : Stage1cTree}
    (h1 : (0 < hx && 2 * (hx / 2) == hx) = true)
    (hlo : checkStage1cTree (x - hx / 2) y (hx / 2) hy lo = true)
    (hhi : checkStage1cTree (x + hx / 2) y (hx / 2) hy hi = true) :
    checkStage1cTree x y hx hy (.splitX lo hi) = true := by
  unfold checkStage1cTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩

theorem combine_s1c_splitY {x y hx hy : Int} {lo hi : Stage1cTree}
    (h1 : (0 < hy && 2 * (hy / 2) == hy) = true)
    (hlo : checkStage1cTree x (y - hy / 2) hx (hy / 2) lo = true)
    (hhi : checkStage1cTree x (y + hy / 2) hx (hy / 2) hi = true) :
    checkStage1cTree x y hx hy (.splitY lo hi) = true := by
  unfold checkStage1cTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩

theorem combine_splitX2 {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {negY3 : Bool} {lo hi : TwoVarTree}
    (h1 : (0 < hx2 && 2 * (hx2 / 2) == hx2) = true)
    (hlo : checkTwoVarTree (x2 - hx2 / 2) y2 (hx2 / 2) hy2 x3 y3 hx3 hy3 negY3 lo = true)
    (hhi : checkTwoVarTree (x2 + hx2 / 2) y2 (hx2 / 2) hy2 x3 y3 hx3 hy3 negY3 hi = true) :
    checkTwoVarTree x2 y2 hx2 hy2 x3 y3 hx3 hy3 negY3 (.splitX2 lo hi) = true := by
  unfold checkTwoVarTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩

theorem combine_splitY2 {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {negY3 : Bool} {lo hi : TwoVarTree}
    (h1 : (0 < hy2 && 2 * (hy2 / 2) == hy2) = true)
    (hlo : checkTwoVarTree x2 (y2 - hy2 / 2) hx2 (hy2 / 2) x3 y3 hx3 hy3 negY3 lo = true)
    (hhi : checkTwoVarTree x2 (y2 + hy2 / 2) hx2 (hy2 / 2) x3 y3 hx3 hy3 negY3 hi = true) :
    checkTwoVarTree x2 y2 hx2 hy2 x3 y3 hx3 hy3 negY3 (.splitY2 lo hi) = true := by
  unfold checkTwoVarTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩

theorem combine_splitX3 {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {negY3 : Bool} {lo hi : TwoVarTree}
    (h1 : (0 < hx3 && 2 * (hx3 / 2) == hx3) = true)
    (hlo : checkTwoVarTree x2 y2 hx2 hy2 (x3 - hx3 / 2) y3 (hx3 / 2) hy3 negY3 lo = true)
    (hhi : checkTwoVarTree x2 y2 hx2 hy2 (x3 + hx3 / 2) y3 (hx3 / 2) hy3 negY3 hi = true) :
    checkTwoVarTree x2 y2 hx2 hy2 x3 y3 hx3 hy3 negY3 (.splitX3 lo hi) = true := by
  unfold checkTwoVarTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩

theorem combine_splitY3 {x2 y2 hx2 hy2 x3 y3 hx3 hy3 : Int} {negY3 : Bool} {lo hi : TwoVarTree}
    (h1 : (0 < hy3 && 2 * (hy3 / 2) == hy3) = true)
    (hlo : checkTwoVarTree x2 y2 hx2 hy2 x3 (y3 - hy3 / 2) hx3 (hy3 / 2) negY3 lo = true)
    (hhi : checkTwoVarTree x2 y2 hx2 hy2 x3 (y3 + hy3 / 2) hx3 (hy3 / 2) negY3 hi = true) :
    checkTwoVarTree x2 y2 hx2 hy2 x3 y3 hx3 hy3 negY3 (.splitY3 lo hi) = true := by
  unfold checkTwoVarTree
  simp only [Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨h1.1, h1.2⟩, hlo⟩, hhi⟩


end DualSmale
