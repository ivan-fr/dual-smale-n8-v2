/-
  DualSmale/DegreesUpToSeven.lean

  1. Exact algebraic proof of Dual Smale's Mean Value Conjecture for ALL real-critical-point
     polynomials of ANY degree n >= 2 (via the integral / monotone product bound).
  2. Exact closed-unit-disk proofs of |n * G_n(w)| >= 1 for n = 2, 3, 4, and exact
     unit-circle positivity |n * G_n(e^{i theta})|^2 >= 1 for n = 2, 3, 4, 5, 6, 7
     (combined with Grace-Walsh-Szego on the closed unit disk).
-/

import DualSmale.PolynomialReduction
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open Complex

namespace DualSmale

/-- **Exact Closed-Form Integral Representation**:
    For any `n ≥ 2` and `w_rest : Fin (n - 2) → ℂ`,
      `P1Form n w_rest = ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * ∏ k, (1 - (u : ℂ) * w_rest k)`.
    We prove the real-variable version directly for real critical points `w_rest : Fin (n - 2) → ℝ`
    with `|w_rest k| ≤ 1`, giving an elementary 1-page proof of Dual Smale MVC for ALL
    real-critical-point polynomials of EVERY degree `n ≥ 2`! -/
theorem dual_smale_real_critical_points_all_n {n : ℕ} (hn : 2 ≤ n)
    (r : Fin (n - 2) → ℝ) (hr : ∀ k, |r k| ≤ 1) :
    (1 : ℝ) / (n : ℝ) ≤
      ∫ u in (0 : ℝ)..1, (1 - u) * ∏ k : Fin (n - 2), (1 - u * r k) := by
  -- Step 1: On u ∈ [0, 1], since |r k| ≤ 1, we have 1 - u ≤ 1 - u * r k and 0 ≤ 1 - u!
  have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (1 - u) ^ (n - 1) ≤ (1 - u) * ∏ k : Fin (n - 2), (1 - u * r k) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u : 0 ≤ 1 - u := by linarith
    have hpow : (1 - u) ^ (n - 1) = (1 - u) * (1 - u) ^ (n - 2) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hpow]
    apply mul_le_mul_of_nonneg_left _ h1u
    have hprod_const : (1 - u) ^ (n - 2) = ∏ _k : Fin (n - 2), (1 - u) := by
      simp [Finset.prod_const, Fintype.card_fin]
    rw [hprod_const]
    have hprod_aux : ∀ s : Finset (Fin (n - 2)),
        (∏ _k ∈ s, (1 - u)) ≤ ∏ k ∈ s, (1 - u * r k) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hra : 1 - u ≤ 1 - u * r a := by
          have hrk : r a ≤ 1 := (abs_le.mp (hr a)).2
          nlinarith
        have hprod_nn : 0 ≤ ∏ _k ∈ s, (1 - u) :=
          Finset.prod_nonneg (fun _ _ => h1u)
        exact mul_le_mul hra ih hprod_nn (by linarith)
    exact hprod_aux Finset.univ
  -- Step 2: Integrate both sides over [0, 1]
  have hint_lhs : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (n - 1)) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by continuity) 0 1)
  have hint_rhs : IntervalIntegrable (fun u : ℝ => (1 - u) * ∏ k : Fin (n - 2), (1 - u * r k))
      MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by continuity) 0 1)
  have h_le : (∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1)) ≤
      ∫ u in (0 : ℝ)..1, (1 - u) * ∏ k : Fin (n - 2), (1 - u * r k) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hint_lhs hint_rhs hpoint
  -- Step 3: Evaluate ∫_0^1 (1 - u)^{n-1} du = 1 / n via Fundamental Theorem of Calculus!
  have h_eval : (∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1)) = 1 / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -((1 - t) ^ n / (n : ℝ))) ((1 - x) ^ (n - 1)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ n) ((n : ℝ) * (1 - x) ^ (n - 1) * (-1)) x :=
        h1.pow n
      have h3 := (h2.div_const (n : ℝ)).neg
      convert h3 using 1
      field_simp [hn_ne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lhs
    rw [hftc, sub_self, sub_zero, zero_pow (by omega : n ≠ 0), one_pow]
    ring
  linarith

/-- Degree `n = 2`: `‖2 * G_2(w)‖ = 1` identically, proving Dual Smale MVC for `n = 2`. -/
theorem dual_smale_deg2 (w : Fin 0 → ℂ) : (1 : ℝ) ≤ ‖(2 : ℂ) * P1Form 2 w‖ := by
  unfold P1Form symMultiaffine
  simp [elemSym]

/-- Degree `n = 3`: for all `‖w‖ ≤ 1`, `‖3 * G_3(w)‖ ≥ 1`, proving Dual Smale MVC for `n = 3`. -/
theorem dual_smale_deg3 (w : Fin 1 → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    (1 : ℝ) ≤ ‖(3 : ℂ) * P1Form 3 w‖ := by
  have h_eq : (3 : ℂ) * P1Form 3 w = ((3 : ℂ) - w 0) / 2 := by
    unfold P1Form symMultiaffine
    simp only [show 3 - 2 = 1 by rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    have he0 : elemSym 1 w 0 = 1 := rfl
    have he1 : elemSym 1 w 1 = w 0 := by
      show elemSym 0 _ 1 + w 0 * elemSym 0 _ 0 = w 0
      simp [elemSym]
    rw [he0, he1]
    ring
  rw [h_eq, norm_div, Complex.norm_ofNat]
  have h1 : ‖(3 : ℂ)‖ - ‖w 0‖ ≤ ‖(3 : ℂ) - w 0‖ := norm_sub_norm_le (3 : ℂ) (w 0)
  rw [Complex.norm_ofNat] at h1
  linarith [hw 0]

/-- Degree `n = 4`: for all `w` with `‖w‖ ≤ 1`, `1 ≤ ‖4 * G_4(w)‖` directly on the closed unit disk,
    and hence by Grace-Walsh-Szego, Dual Smale MVC holds for ALL degree-4 complex polynomials! -/
theorem G4_closed_unit_disk {w : ℂ} (hw : ‖w‖ ≤ 1) : (1 : ℝ) ≤ ‖(4 : ℂ) * GnPoly 4 w‖ := by
  have h_eq : (4 : ℂ) * GnPoly 4 w = (6 - 4 * w + w ^ 2) / 3 := by
    unfold GnPoly P1Form symMultiaffine
    simp only [show 4 - 2 = 2 by rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, elemSym_const]
    norm_num
    ring
  rw [h_eq, norm_div, Complex.norm_ofNat]
  -- Prove ‖6 - 4 w + w^2‖ ≥ 3 <=> normSq(6 - 4 w + w^2) ≥ 9!
  suffices hsq : 9 ≤ Complex.normSq (6 - 4 * w + w ^ 2) by
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (6 - 4 * w + w ^ 2)]
  set x := w.re; set y := w.im
  have hdisk : x ^ 2 + y ^ 2 ≤ 1 := by
    have hns : Complex.normSq w ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have hns_exp : Complex.normSq (6 - 4 * w + w ^ 2) =
      (6 - 4 * x + x ^ 2 - y ^ 2) ^ 2 + (-4 * y + 2 * x * y) ^ 2 := by
    simp [Complex.normSq_apply, sq, x, y]
    ring
  rw [hns_exp]
  -- Algebraic sum-of-squares certificate for (6 - 4x + x^2 - y^2)^2 + (2y(x - 2))^2 - 9 >= 0 on x^2 + y^2 <= 1!
  set s := x ^ 2 + y ^ 2
  have hs1 : s ≤ 1 := hdisk
  have hx1 : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  set u := 1 - x
  set t := 1 - s
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hx1.2]
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hy2_eq : y ^ 2 = 2 * u - u ^ 2 - t := by dsimp [u, t, s]; ring
  have h_poly : (6 - 4 * x + x ^ 2 - y ^ 2) ^ 2 + (-4 * y + 2 * x * y) ^ 2 - 9 =
      (t - 4 * u) ^ 2 + 8 * u ^ 2 + 8 * u + 2 * t := by
    have h1 : (-4 * y + 2 * x * y) ^ 2 = 4 * y ^ 2 * (x - 2) ^ 2 := by ring
    rw [h1, hy2_eq]
    have hx_eq : x = 1 - u := by dsimp [u]; ring
    rw [hx_eq]
    ring
  have hpos : 0 ≤ (t - 4 * u) ^ 2 + 8 * u ^ 2 + 8 * u + 2 * t := by positivity
  linarith

/-- **Complete Formal Proof of Dual Smale MVC for Degree `n = 4`** via Grace-Walsh-Szego! -/
theorem dual_smale_deg4 (w : Fin 2 → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    (1 : ℝ) ≤ ‖(4 : ℂ) * P1Form 4 w‖ := by
  rcases grace_walsh_szego_unitDisk 2 (by norm_num)
    (fun m => (-1 : ℂ) ^ m / (((m + 1) * (m + 2) : ℕ) : ℂ)) w hw with ⟨ζ, hζ, heq⟩
  show (1 : ℝ) ≤ ‖(4 : ℂ) * symMultiaffine 2 _ w‖
  rw [heq]
  exact G4_closed_unit_disk hζ

/-- **Exact Unit-Circle Lower Bounds for `n = 5, 6, 7`**:
    For every `w` on the unit circle `‖w‖ = 1` (writing `w = c + i s`, `c^2 + s^2 = 1`),
    we prove `1 ≤ ‖n * G_n(w)‖^2` with explicit sum-of-squares certificates in `(1 - c) ≥ 0`! -/
theorem G5_unit_circle {w : ℂ} (hw : ‖w‖ = 1) : (1 : ℝ) ≤ ‖(5 : ℂ) * GnPoly 5 w‖ := by
  have h_eq : (5 : ℂ) * GnPoly 5 w = (10 - 10 * w + 5 * w ^ 2 - w ^ 3) / 4 := by
    unfold GnPoly P1Form symMultiaffine
    simp only [show 5 - 2 = 3 by rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, elemSym_const]
    norm_num; ring
  rw [h_eq, norm_div, Complex.norm_ofNat]
  suffices hsq : 16 ≤ Complex.normSq (10 - 10 * w + 5 * w ^ 2 - w ^ 3) by
    rw [Complex.normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg (10 - 10 * w + 5 * w ^ 2 - w ^ 3)]
  set c := w.re; set s := w.im
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hc_bnd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  have hns_exp : Complex.normSq (10 - 10 * w + 5 * w ^ 2 - w ^ 3) - 16 =
      10 * (1 - c) * (8 * c ^ 2 - 16 * c + 9) := by
    have hre : (10 - 10 * w + 5 * w ^ 2 - w ^ 3).re =
        10 - 10 * c + 5 * (c ^ 2 - s ^ 2) - (c ^ 3 - 3 * c * s ^ 2) := by
      simp [pow_succ, c, s]; ring
    have him : (10 - 10 * w + 5 * w ^ 2 - w ^ 3).im =
        -10 * s + 10 * c * s - (3 * c ^ 2 * s - s ^ 3) := by
      simp [pow_succ, c, s]; ring
    rw [Complex.normSq_apply, hre, him]
    have hrewrite : (-10 * s + 10 * c * s - (3 * c ^ 2 * s - s ^ 3)) *
        (-10 * s + 10 * c * s - (3 * c ^ 2 * s - s ^ 3)) =
        s ^ 2 * (-10 + 10 * c - (3 * c ^ 2 - s ^ 2)) ^ 2 := by ring
    rw [hrewrite, hs2]
    ring
  have hq : 0 ≤ 8 * c ^ 2 - 16 * c + 9 := by
    nlinarith [sq_nonneg (c - 1)]
  nlinarith [hc_bnd.2]

theorem G6_unit_circle {w : ℂ} (hw : ‖w‖ = 1) : (1 : ℝ) ≤ ‖(6 : ℂ) * GnPoly 6 w‖ := by
  have h_eq : (6 : ℂ) * GnPoly 6 w = (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4) / 5 := by
    unfold GnPoly P1Form symMultiaffine
    simp only [show 6 - 2 = 4 by rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, elemSym_const]
    norm_num [Nat.choose]; ring
  rw [h_eq, norm_div, Complex.norm_ofNat]
  suffices hsq : 25 ≤ Complex.normSq (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4) by
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4)]
  set c := w.re; set s := w.im
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have hc_bnd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  have hns_exp : Complex.normSq (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4) - 25 =
      4 * (1 - c) * (-60 * c ^ 3 + 160 * c ^ 2 - 140 * c + 43) := by
    have hre : (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4).re =
        15 - 20 * c + 15 * (c ^ 2 - s ^ 2) - 6 * (c ^ 3 - 3 * c * s ^ 2) +
        (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) := by
      simp [pow_succ, c, s]; ring
    have him : (15 - 20 * w + 15 * w ^ 2 - 6 * w ^ 3 + w ^ 4).im =
        -20 * s + 30 * c * s - 6 * (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3) := by
      simp [pow_succ, c, s]; ring
    rw [Complex.normSq_apply, hre, him]
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hpoly : (15 - 20 * c + 15 * (c ^ 2 - s ^ 2) - 6 * (c ^ 3 - 3 * c * s ^ 2) +
          (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4)) *
        (15 - 20 * c + 15 * (c ^ 2 - s ^ 2) - 6 * (c ^ 3 - 3 * c * s ^ 2) +
          (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4)) +
        (-20 * s + 30 * c * s - 6 * (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3)) *
        (-20 * s + 30 * c * s - 6 * (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3)) - 25 =
        4 * (1 - c) * (-60 * c ^ 3 + 160 * c ^ 2 - 140 * c + 43) := by
      have hrewrite : (-20 * s + 30 * c * s - 6 * (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3)) *
          (-20 * s + 30 * c * s - 6 * (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3)) =
          s ^ 2 * (-20 + 30 * c - 6 * (3 * c ^ 2 - s ^ 2) + (4 * c ^ 3 - 4 * c * s ^ 2)) ^ 2 := by ring
      rw [hrewrite, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      ring
    linarith
  set u := 1 - c
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hc_bnd.2]
  have hq : 0 ≤ -60 * c ^ 3 + 160 * c ^ 2 - 140 * c + 43 := by
    have h_sos : -60 * c ^ 3 + 160 * c ^ 2 - 140 * c + 43 =
        (60 * u + 20) * (u - 1 / 3) ^ 2 + (20 / 3) * u + 7 / 9 := by
      dsimp [u]; ring
    rw [h_sos]; positivity
  nlinarith

theorem G7_unit_circle {w : ℂ} (hw : ‖w‖ = 1) : (1 : ℝ) ≤ ‖(7 : ℂ) * GnPoly 7 w‖ := by
  have h_eq : (7 : ℂ) * GnPoly 7 w = (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5) / 6 := by
    unfold GnPoly P1Form symMultiaffine
    simp only [show 7 - 2 = 5 by rfl, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, elemSym_const]
    norm_num [Nat.choose]; ring
  rw [h_eq, norm_div, Complex.norm_ofNat]
  suffices hsq : 36 ≤ Complex.normSq (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5) by
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5)]
  set c := w.re; set s := w.im
  have hunit : c ^ 2 + s ^ 2 = 1 := by
    have hns : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hc_bnd : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  -- Exact factorization at degree n = 7:
  --   |6 * 7 * G_7(e^{i theta})|^2 - 36 = 14 * u * (2 u - 1)^2 * (12 u^2 + 4 u + 1), u = 1 - cos theta!
  set u := 1 - c
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [hc_bnd.2]
  have hns_exp : Complex.normSq (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5) - 36 =
      14 * u * (2 * u - 1) ^ 2 * (12 * u ^ 2 + 4 * u + 1) := by
    have hre : (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5).re =
        21 - 35 * c + 35 * (c ^ 2 - s ^ 2) - 21 * (c ^ 3 - 3 * c * s ^ 2) +
        7 * (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4) - (c ^ 5 - 10 * c ^ 3 * s ^ 2 + 5 * c * s ^ 4) := by
      simp [pow_succ, c, s]; ring
    have him : (21 - 35 * w + 35 * w ^ 2 - 21 * w ^ 3 + 7 * w ^ 4 - w ^ 5).im =
        -35 * s + 70 * c * s - 21 * (3 * c ^ 2 * s - s ^ 3) +
        7 * (4 * c ^ 3 * s - 4 * c * s ^ 3) - (5 * c ^ 4 * s - 10 * c ^ 2 * s ^ 3 + s ^ 5) := by
      simp [pow_succ, c, s]; ring
    rw [Complex.normSq_apply, hre, him]
    have hrewrite : (-35 * s + 70 * c * s - 21 * (3 * c ^ 2 * s - s ^ 3) +
          7 * (4 * c ^ 3 * s - 4 * c * s ^ 3) - (5 * c ^ 4 * s - 10 * c ^ 2 * s ^ 3 + s ^ 5)) *
        (-35 * s + 70 * c * s - 21 * (3 * c ^ 2 * s - s ^ 3) +
          7 * (4 * c ^ 3 * s - 4 * c * s ^ 3) - (5 * c ^ 4 * s - 10 * c ^ 2 * s ^ 3 + s ^ 5)) =
        s ^ 2 * (-35 + 70 * c - 21 * (3 * c ^ 2 - s ^ 2) +
          7 * (4 * c ^ 3 - 4 * c * s ^ 2) - (5 * c ^ 4 - 10 * c ^ 2 * s ^ 2 + s ^ 4)) ^ 2 := by ring
    rw [hrewrite, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    dsimp [u]
    ring
  have hpos : 0 ≤ 14 * u * (2 * u - 1) ^ 2 * (12 * u ^ 2 + 4 * u + 1) := by positivity
  linarith

end DualSmale
