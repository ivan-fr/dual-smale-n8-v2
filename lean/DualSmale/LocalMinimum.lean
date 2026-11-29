/-
  DualSmale/LocalMinimum.lean

  1. Strict Local Minimum Quadratic Form Theorem for ALL degrees n >= 3:
     Around the extremal polynomial P_n(z) = (1 - (1 - z)^n) / n (all w_k = 1),
     for any perturbation w_k = 1 + x_k + i y_k inside the closed unit disk
     (so 2 x_k + x_k^2 + y_k^2 <= 0), the second-order expansion of |n P(1)|^2
     is strictly positive definite with explicit constant n / ((n-1)^2 (n-2)).

  2. Stage 0 Quantitative Local Ball Theorem for degree n = 8:
     For ALL (a, v) in the closed unit polydisk D^2 \ {(1, 1)} with
     max(‖a - 1‖, ‖v - 1‖) <= 1 / 100, we have strictly ‖8 * H_8(a, v)‖ > 1.
-/

import DualSmale.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmale

/-- **Universal Second-Order Strict Positivity Theorem (ALL degrees `n ≥ 3`)**:
    For any `n ≥ 3` and any real `x_k, y_k` (`k : Fin (n - 2)`) satisfying the closed unit disk
    condition `2 * x_k + x_k^2 + y_k^2 ≤ 0` (i.e. `‖1 + x_k + i y_k‖ ≤ 1`),
    the exact second-order term of `|n * P(1)|^2 - 1` satisfies:
      `2/(n-1) * ∑ (-x_k) - 4/((n-1)(n-2)) * ∑_{j<k} y_j y_k + 1/(n-1)^2 * (∑ y_k)^2`
      `≥ n / ((n-1)^2 * (n-2)) * ∑ y_k^2 + 1/(n-1) * ∑ x_k^2`. -/
theorem universal_local_quadratic_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (x y : Fin (n - 2) → ℝ)
    (hdisk : ∀ k, 2 * x k + (x k) ^ 2 + (y k) ^ 2 ≤ 0) :
    (2 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) -
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ) ^ 2) * (∑ k, y k) ^ 2
    ≥ ((n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (x k) ^ 2) := by
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  -- Step 1: From 2 x_k + x_k^2 + y_k^2 <= 0, we have -x_k >= (x_k^2 + y_k^2)/2
  have hx_sum : ∑ k, ((x k) ^ 2 + (y k) ^ 2) / 2 ≤ ∑ k, (-x k) := by
    apply Finset.sum_le_sum
    intro k _
    linarith [hdisk k]
  -- Step 2: Cauchy-Schwarz on Fin (n - 2): (∑ y_k)^2 <= (n - 2) * ∑ y_k^2
  have hcs : (∑ k : Fin (n - 2), y k) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * ∑ k : Fin (n - 2), (y k) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (y i - y j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (y i - y j) ^ 2 =
        2 * (((n - 2 : ℕ) : ℝ) * ∑ k : Fin (n - 2), (y k) ^ 2 - (∑ k : Fin (n - 2), y k) ^ 2) := by
      have h2 : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), 2 * y i * y j = 2 * (∑ i : Fin (n - 2), y i) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
      ring
    linarith
  set Sx2 : ℝ := ∑ k, (x k) ^ 2
  set Sy2 : ℝ := ∑ k, (y k) ^ 2
  set Sy : ℝ := ∑ k, y k
  set m1 : ℝ := ((n - 1 : ℕ) : ℝ)
  set m2 : ℝ := ((n - 2 : ℕ) : ℝ)
  have hn_cast : (n : ℝ) = m1 + 1 := by
    dsimp [m1]; exact_mod_cast (show n = (n - 1) + 1 by omega)
  have hm1_m2 : m1 = m2 + 1 := by
    dsimp [m1, m2]; exact_mod_cast (show n - 1 = (n - 2) + 1 by omega)
  have hsum_split : ∑ k, ((x k) ^ 2 + (y k) ^ 2) / 2 = (Sx2 + Sy2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsum_split] at hx_sum
  have hstep1 : (2 / m1) * ((Sx2 + Sy2) / 2) ≤ (2 / m1) * (∑ k, (-x k)) := by
    exact mul_le_mul_of_nonneg_left hx_sum (div_nonneg (by norm_num) (le_of_lt h1_pos))
  -- Clear denominators by multiplying through by m1^2 * m2 > 0
  have hden : 0 < m1 ^ 2 * m2 := mul_pos (sq_pos_of_pos h1_pos) h2_pos
  have hkey : (2 / m1) * ((Sx2 + Sy2) / 2) - (2 / (m1 * m2)) * (Sy ^ 2 - Sy2) + (1 / m1 ^ 2) * Sy ^ 2
      - ((n : ℝ) / (m1 ^ 2 * m2)) * Sy2 - (1 / m1) * Sx2 =
      ((m1 + 1) / (m1 ^ 2 * m2)) * (m2 * Sy2 - Sy ^ 2) := by
    rw [hn_cast, hm1_m2]
    field_simp [ne_of_gt h1_pos, ne_of_gt h2_pos]
    ring
  have hnonneg : 0 ≤ ((m1 + 1) / (m1 ^ 2 * m2)) * (m2 * Sy2 - Sy ^ 2) := by
    apply mul_nonneg
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · linarith [hcs]
  linarith

/-- **Stage 0 Quantitative Local Ball Theorem for `H_8(a, v)`**:
    For ALL `(a, v)` in the closed unit polydisk `‖a‖ ≤ 1, ‖v‖ ≤ 1` with `(a, v) ≠ (1, 1)`
    and `‖a - 1‖ ≤ 1 / 100`, `‖v - 1‖ ≤ 1 / 100`, we have STRICTLY:
      `1 < ‖8 * H_8(a, v)‖`.
    This closes the exact neighborhood around the unique extremal point `(a, v) = (1, 1)`
    for Stage 1c of the outward-rounded Rust certifier! -/
theorem stage0_H8_local_ball {a v : ℂ} (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hne : a ≠ 1 ∨ v ≠ 1)
    (ha_ball : ‖a - 1‖ ≤ 1 / 100) (hv_ball : ‖v - 1‖ ≤ 1 / 100) :
    1 < ‖(8 : ℂ) * P1Form 8 (fun i : Fin 6 => if i = Fin.last 5 then a else v)‖ := by
  set d1 : ℂ := a - 1
  set d2 : ℂ := v - 1
  have ha_eq : a = 1 + d1 := by dsimp [d1]; ring
  have hv_eq : v = 1 + d2 := by dsimp [d2]; ring
  -- Expand 8 * H_8(1 + d1, 1 + d2) in powers of d1, d2 using exact_H8_integer_identity!
  set Z : ℂ := (8 : ℂ) * P1Form 8 (fun i : Fin 6 => if i = Fin.last 5 then a else v)
  have hZ_expand : Z =
      1 - (1 / 7 : ℂ) * d1 - (5 / 7 : ℂ) * d2
      + (5 / 21 : ℂ) * d1 * d2 + (10 / 21 : ℂ) * d2 ^ 2
      + ((-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
         - (2 / 7 : ℂ) * d1 * d2 ^ 2 + (2 / 7 : ℂ) * d1 * d2 ^ 3
         - (5 / 21 : ℂ) * d1 * d2 ^ 4 + (1 / 7 : ℂ) * d1 * d2 ^ 5) := by
    have h105 := exact_H8_integer_identity a v
    have h105_ne : (105 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h105_ne
    calc
      (105 : ℂ) * Z = (105 : ℂ) * 8 * P1Form 8 (fun i : Fin 6 => if i = Fin.last 5 then a else v) := by
        dsimp [Z]; ring
      _ = (420 - 700 * v + 700 * v ^ 2 - 420 * v ^ 3 + 140 * v ^ 4 - 20 * v ^ 5) +
          a * (-140 + 350 * v - 420 * v ^ 2 + 280 * v ^ 3 - 100 * v ^ 4 + 15 * v ^ 5) := h105
      _ = _ := by rw [ha_eq, hv_eq]; ring
  set Q : ℂ := 1 - (1 / 7 : ℂ) * d1 - (5 / 7 : ℂ) * d2 +
      (5 / 21 : ℂ) * d1 * d2 + (10 / 21 : ℂ) * d2 ^ 2
  set R : ℂ := (-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
         - (2 / 7 : ℂ) * d1 * d2 ^ 2 + (2 / 7 : ℂ) * d1 * d2 ^ 3
         - (5 / 21 : ℂ) * d1 * d2 ^ 4 + (1 / 7 : ℂ) * d1 * d2 ^ 5
  have hZQR : Z = Q + R := by rw [hZ_expand]
  -- Unit disk inequalities for d1 = x1 + i y1 and d2 = x2 + i y2:
  set x1 := d1.re; set y1 := d1.im
  set x2 := d2.re; set y2 := d2.im
  have hd1_sq : x1 ^ 2 + y1 ^ 2 = ‖d1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd2_sq : x2 ^ 2 + y2 ^ 2 = ‖d2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdisk1 : 2 * x1 + (x1 ^ 2 + y1 ^ 2) ≤ 0 := by
    have hns : Complex.normSq a ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [ha_eq, Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hns
    linarith
  have hdisk2 : 2 * x2 + (x2 ^ 2 + y2 ^ 2) ≤ 0 := by
    have hns : Complex.normSq v ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
    rw [hv_eq, Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hns
    linarith
  have h1_le : ‖d1‖ ≤ 1 / 100 := ha_ball
  have h2_le : ‖d2‖ ≤ 1 / 100 := hv_ball
  have h1_nn : 0 ≤ ‖d1‖ := norm_nonneg d1
  have h2_nn : 0 ≤ ‖d2‖ := norm_nonneg d2
  have hx1_abs : |x1| ≤ 1 / 100 := le_trans (Complex.abs_re_le_norm d1) h1_le
  have hy1_abs : |y1| ≤ 1 / 100 := le_trans (Complex.abs_im_le_norm d1) h1_le
  have hx2_abs : |x2| ≤ 1 / 100 := le_trans (Complex.abs_re_le_norm d2) h2_le
  have hy2_abs : |y2| ≤ 1 / 100 := le_trans (Complex.abs_im_le_norm d2) h2_le
  have hx1_bnd : -1 / 100 ≤ x1 ∧ x1 ≤ 0 := ⟨by linarith [abs_le.mp hx1_abs], by nlinarith⟩
  have hx2_bnd : -1 / 100 ≤ x2 ∧ x2 ≤ 0 := ⟨by linarith [abs_le.mp hx2_abs], by nlinarith⟩
  -- Non-zero total norm squared: D2 = ‖d1‖^2 + ‖d2‖^2 > 0
  set D2 : ℝ := ‖d1‖ ^ 2 + ‖d2‖ ^ 2
  have hD2_pos : 0 < D2 := by
    rcases hne with hne1 | hne2
    · have hpos : 0 < ‖d1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
      dsimp [D2]; nlinarith
    · have hpos : 0 < ‖d2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
      dsimp [D2]; nlinarith
  -- Step A: Tight bound ‖R‖ ≤ (2 / 100) * ‖d2‖^2 (every term of R carries a factor of d2^2!)
  have hR_tight : ‖R‖ ≤ (2 / 100 : ℝ) * ‖d2‖ ^ 2 := by
    have h_tri : ‖R‖ ≤
        (2 / 7) * ‖d2‖ ^ 3 + (1 / 7) * ‖d2‖ ^ 4 + (1 / 21) * ‖d2‖ ^ 5 +
        (2 / 7) * ‖d1‖ * ‖d2‖ ^ 2 + (2 / 7) * ‖d1‖ * ‖d2‖ ^ 3 +
        (5 / 21) * ‖d1‖ * ‖d2‖ ^ 4 + (1 / 7) * ‖d1‖ * ‖d2‖ ^ 5 := by
      dsimp [R]
      calc
        ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
            - (2 / 7 : ℂ) * d1 * d2 ^ 2 + (2 / 7 : ℂ) * d1 * d2 ^ 3
            - (5 / 21 : ℂ) * d1 * d2 ^ 4 + (1 / 7 : ℂ) * d1 * d2 ^ 5‖
          ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
              - (2 / 7 : ℂ) * d1 * d2 ^ 2 + (2 / 7 : ℂ) * d1 * d2 ^ 3
              - (5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := norm_add_le _ _
        _ ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
              - (2 / 7 : ℂ) * d1 * d2 ^ 2 + (2 / 7 : ℂ) * d1 * d2 ^ 3‖ +
              ‖(5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := by
              linarith [norm_sub_le ((-2/7 : ℂ)*d2^3 + (1/7 : ℂ)*d2^4 - (1/21 : ℂ)*d2^5 - (2/7 : ℂ)*d1*d2^2 + (2/7 : ℂ)*d1*d2^3) ((5/21 : ℂ)*d1*d2^4)]
        _ ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5
              - (2 / 7 : ℂ) * d1 * d2 ^ 2‖ + ‖(2 / 7 : ℂ) * d1 * d2 ^ 3‖ +
              ‖(5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := by
              linarith [norm_add_le ((-2/7 : ℂ)*d2^3 + (1/7 : ℂ)*d2^4 - (1/21 : ℂ)*d2^5 - (2/7 : ℂ)*d1*d2^2) ((2/7 : ℂ)*d1*d2^3)]
        _ ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4 - (1 / 21 : ℂ) * d2 ^ 5‖ +
              ‖(2 / 7 : ℂ) * d1 * d2 ^ 2‖ + ‖(2 / 7 : ℂ) * d1 * d2 ^ 3‖ +
              ‖(5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := by
              linarith [norm_sub_le ((-2/7 : ℂ)*d2^3 + (1/7 : ℂ)*d2^4 - (1/21 : ℂ)*d2^5) ((2/7 : ℂ)*d1*d2^2)]
        _ ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3 + (1 / 7 : ℂ) * d2 ^ 4‖ + ‖(1 / 21 : ℂ) * d2 ^ 5‖ +
              ‖(2 / 7 : ℂ) * d1 * d2 ^ 2‖ + ‖(2 / 7 : ℂ) * d1 * d2 ^ 3‖ +
              ‖(5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := by
              linarith [norm_sub_le ((-2/7 : ℂ)*d2^3 + (1/7 : ℂ)*d2^4) ((1/21 : ℂ)*d2^5)]
        _ ≤ ‖(-2 / 7 : ℂ) * d2 ^ 3‖ + ‖(1 / 7 : ℂ) * d2 ^ 4‖ + ‖(1 / 21 : ℂ) * d2 ^ 5‖ +
              ‖(2 / 7 : ℂ) * d1 * d2 ^ 2‖ + ‖(2 / 7 : ℂ) * d1 * d2 ^ 3‖ +
              ‖(5 / 21 : ℂ) * d1 * d2 ^ 4‖ + ‖(1 / 7 : ℂ) * d1 * d2 ^ 5‖ := by
              linarith [norm_add_le ((-2/7 : ℂ)*d2^3) ((1/7 : ℂ)*d2^4)]
        _ = _ := by
              simp only [norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat, norm_one]
    have h2_le1 : ‖d2‖ ≤ 1 := by linarith
    have h1_le1 : ‖d1‖ ≤ 1 := by linarith
    have h2_sq_nn : 0 ≤ ‖d2‖ ^ 2 := sq_nonneg _
    have h23 : ‖d2‖ ^ 3 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      rw [show ‖d2‖ ^ 3 = ‖d2‖ * ‖d2‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h2_le h2_sq_nn
    have h24 : ‖d2‖ ^ 4 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      calc ‖d2‖ ^ 4 = ‖d2‖ * ‖d2‖ ^ 3 := by ring
        _ ≤ 1 * ((1 / 100) * ‖d2‖ ^ 2) := mul_le_mul h2_le1 h23 (by positivity) (by norm_num)
        _ = (1 / 100) * ‖d2‖ ^ 2 := one_mul _
    have h25 : ‖d2‖ ^ 5 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      calc ‖d2‖ ^ 5 = ‖d2‖ * ‖d2‖ ^ 4 := by ring
        _ ≤ 1 * ((1 / 100) * ‖d2‖ ^ 2) := mul_le_mul h2_le1 h24 (by positivity) (by norm_num)
        _ = (1 / 100) * ‖d2‖ ^ 2 := one_mul _
    have h122 : ‖d1‖ * ‖d2‖ ^ 2 ≤ (1 / 100) * ‖d2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1_le h2_sq_nn
    have h123 : ‖d1‖ * ‖d2‖ ^ 3 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 3 ≤ 1 * ((1 / 100) * ‖d2‖ ^ 2) := mul_le_mul h1_le1 h23 (by positivity) (by norm_num)
        _ = (1 / 100) * ‖d2‖ ^ 2 := one_mul _
    have h124 : ‖d1‖ * ‖d2‖ ^ 4 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 4 ≤ 1 * ((1 / 100) * ‖d2‖ ^ 2) := mul_le_mul h1_le1 h24 (by positivity) (by norm_num)
        _ = (1 / 100) * ‖d2‖ ^ 2 := one_mul _
    have h125 : ‖d1‖ * ‖d2‖ ^ 5 ≤ (1 / 100) * ‖d2‖ ^ 2 := by
      calc ‖d1‖ * ‖d2‖ ^ 5 ≤ 1 * ((1 / 100) * ‖d2‖ ^ 2) := mul_le_mul h1_le1 h25 (by positivity) (by norm_num)
        _ = (1 / 100) * ‖d2‖ ^ 2 := one_mul _
    linarith
  have hQ_re : Q.re = 1 - x1 / 7 - 5 * x2 / 7 + (5 / 21) * (x1 * x2 - y1 * y2) +
      (10 / 21) * (x2 ^ 2 - y2 ^ 2) := by
    simp [Q, x1, y1, x2, y2, sq]
    ring
  have hQ_im : Q.im = -y1 / 7 - 5 * y2 / 7 + (5 / 21) * (x1 * y2 + x2 * y1) +
      (20 / 21) * (x2 * y2) := by
    simp [Q, x1, y1, x2, y2, sq]
    ring
  -- Step B: Prove ‖Q‖^2 > (1 + (2/100) * ‖d2‖^2)^2!
  -- Write Q.re = 1 + A + B_re, Q.im = C + B_im where:
  --   A = -x1/7 - 5*x2/7 - (5/21)*y1*y2 - (10/21)*y2^2
  --   B_re = (5/21)*x1*x2 + (10/21)*x2^2  (>= 0 since x1, x2 <= 0!)
  --   C = -y1/7 - 5*y2/7
  --   B_im = (5/21)*(x1*y2 + x2*y1) + (20/21)*(x2*y2)
  set B_re : ℝ := (5 / 21) * x1 * x2 + (10 / 21) * x2 ^ 2
  set A : ℝ := -x1 / 7 - 5 * x2 / 7 - (5 / 21) * y1 * y2 - (10 / 21) * y2 ^ 2
  set C_im : ℝ := -y1 / 7 - 5 * y2 / 7
  set B_im : ℝ := (5 / 21) * (x1 * y2 + x2 * y1) + (20 / 21) * (x2 * y2)
  have hQre_eq : Q.re = 1 + A + B_re := by rw [hQ_re]; dsimp [A, B_re]; ring
  have hQim_eq : Q.im = C_im + B_im := by rw [hQ_im]; dsimp [C_im, B_im]; ring
  have hBre_nn : 0 ≤ B_re := by
    dsimp [B_re]
    nlinarith only [hx1_bnd.2, hx2_bnd.2, sq_nonneg x2]
  have h1A_pos : 0 ≤ 1 + A := by
    dsimp [A]
    have hy1_sq : y1 ^ 2 ≤ 1 / 10000 := by
      rw [← sq_abs y1]; nlinarith only [hy1_abs, abs_nonneg y1]
    have hy2_sq : y2 ^ 2 ≤ 1 / 10000 := by
      rw [← sq_abs y2]; nlinarith only [hy2_abs, abs_nonneg y2]
    nlinarith only [hx1_bnd.2, hx2_bnd.2, hy1_sq, hy2_sq, sq_nonneg (y1 - y2)]
  -- Therefore Q.re^2 >= (1 + A)^2 >= 1 + 2*A!
  have hQre_sq : 1 + 2 * A ≤ Q.re ^ 2 := by
    rw [hQre_eq]
    nlinarith only [hBre_nn, h1A_pos, sq_nonneg A, sq_nonneg B_re]
  have hCB : -((1 / 500 : ℝ) * y1 ^ 2 + (1 / 25 : ℝ) * y2 ^ 2) ≤ 2 * C_im * B_im := by
    have h1 : |C_im| ≤ (|y1| + 5 * |y2|) / 7 := by
      dsimp [C_im]
      calc |-y1 / 7 - 5 * y2 / 7| = |(y1 + 5 * y2) / 7| := by
              rw [show -y1 / 7 - 5 * y2 / 7 = -((y1 + 5 * y2) / 7) by ring, abs_neg]
        _ = |y1 + 5 * y2| / 7 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
        _ ≤ (|y1| + |5 * y2|) / 7 := by linarith only [abs_add_le y1 (5 * y2)]
        _ = (|y1| + 5 * |y2|) / 7 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h2 : |B_im| ≤ (1 / 100 : ℝ) * ((5 / 21) * |y1| + (25 / 21) * |y2|) := by
      dsimp [B_im]
      calc |(5 / 21) * (x1 * y2 + x2 * y1) + (20 / 21) * (x2 * y2)|
          ≤ |(5 / 21) * (x1 * y2 + x2 * y1)| + |(20 / 21) * (x2 * y2)| := abs_add_le _ _
        _ = (5 / 21) * |x1 * y2 + x2 * y1| + (20 / 21) * |x2 * y2| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5/21), abs_of_pos (by norm_num : (0:ℝ) < 20/21)]
        _ ≤ (5 / 21) * (|x1 * y2| + |x2 * y1|) + (20 / 21) * |x2 * y2| := by
              linarith only [abs_add_le (x1 * y2) (x2 * y1)]
        _ = (5 / 21) * (|x1| * |y2| + |x2| * |y1|) + (20 / 21) * (|x2| * |y2|) := by
              simp only [abs_mul]
        _ ≤ (5 / 21) * ((1 / 100) * |y2| + (1 / 100) * |y1|) + (20 / 21) * ((1 / 100) * |y2|) := by
              nlinarith only [hx1_abs, hx2_abs, abs_nonneg y1, abs_nonneg y2]
        _ = (1 / 100 : ℝ) * ((5 / 21) * |y1| + (25 / 21) * |y2|) := by ring
    have hprod : |2 * C_im * B_im| ≤ (1 / 500 : ℝ) * y1 ^ 2 + (1 / 25 : ℝ) * y2 ^ 2 := by
      have hmul : |2 * C_im * B_im| = 2 * |C_im| * |B_im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [hmul]
      have h_le := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have hsq1 : |y1| ^ 2 = y1 ^ 2 := sq_abs y1
      have hsq2 : |y2| ^ 2 = y2 ^ 2 := sq_abs y2
      nlinarith only [h_le, hsq1, hsq2, sq_nonneg (|y1| - 5 * |y2|)]
    linarith only [(abs_le.mp hprod).1]
  have hQim_sq : C_im ^ 2 - ((1 / 500 : ℝ) * y1 ^ 2 + (1 / 25 : ℝ) * y2 ^ 2) ≤ Q.im ^ 2 := by
    rw [hQim_eq]
    nlinarith only [hCB, sq_nonneg B_im]
  -- Now combine hQre_sq and hQim_sq to prove ‖Q‖^2 > (1 + (2/100) * ‖d2‖^2)^2!
  have hQ_norm_sq : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hQ_gt : (1 + (2 / 100 : ℝ) * ‖d2‖ ^ 2) ^ 2 < ‖Q‖ ^ 2 := by
    rw [hQ_norm_sq]
    have h2_sq_le : ‖d2‖ ^ 2 ≤ 1 / 10000 := by nlinarith only [h2_le, h2_nn]
    have h_quad : (1 / 7) * x1 ^ 2 + (5 / 7) * x2 ^ 2 + (4 / 147) * y1 ^ 2 + (20 / 147) * y2 ^ 2
        ≤ 2 * A + C_im ^ 2 := by
      dsimp [A, C_im]
      nlinarith only [hdisk1, hdisk2, sq_nonneg (y1 - y2)]
    rw [← hd2_sq] at h2_sq_le ⊢
    have h_strict : 0 < (1 / 7 : ℝ) * x1 ^ 2 + (4 / 147 - 1 / 500 : ℝ) * y1 ^ 2 +
        (5 / 7 - 5 / 100 : ℝ) * x2 ^ 2 + (20 / 147 - 1 / 25 - 5 / 100 : ℝ) * y2 ^ 2 := by
      have hpos : 0 < x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2 := by
        dsimp [D2] at hD2_pos
        linarith only [hd1_sq, hd2_sq, hD2_pos]
      nlinarith only [hpos, sq_nonneg x1, sq_nonneg y1, sq_nonneg x2, sq_nonneg y2]
    have h4 : (x2 ^ 2 + y2 ^ 2) ^ 2 ≤ (1 / 10000) * (x2 ^ 2 + y2 ^ 2) := by
      nlinarith only [h2_sq_le, sq_nonneg x2, sq_nonneg y2]
    have hexp : (1 + (2 / 100 : ℝ) * (x2 ^ 2 + y2 ^ 2)) ^ 2 =
        1 + (4 / 100) * (x2 ^ 2 + y2 ^ 2) + (4 / 10000) * (x2 ^ 2 + y2 ^ 2) ^ 2 := by ring
    linarith only [hexp, hQre_sq, hQim_sq, h_quad, h_strict, h4, sq_nonneg x2, sq_nonneg y2]
  -- Conclude 1 < ‖Z‖ via reverse triangle inequality ‖Q‖ - ‖R‖ ≤ ‖Q + R‖ = ‖Z‖!
  have hQ_gt_lin : 1 + (2 / 100 : ℝ) * ‖d2‖ ^ 2 < ‖Q‖ := by
    nlinarith only [hQ_gt, norm_nonneg Q, sq_nonneg ‖d2‖]
  have hrev : ‖Q‖ - ‖R‖ ≤ ‖Z‖ := by
    rw [hZQR]
    have h1 := norm_sub_le (Q + R) R
    rw [add_sub_cancel_right] at h1
    linarith only [h1]
  linarith only [hQ_gt_lin, hR_tight, hrev]


/-! ### Exact Shift Expansion of `n * P1Form n (1 + δ)` and Genuine Strict Local Minimum on `P1Form` -/

private lemma elemSym_eq_zero_of_lt_local : ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ), m < k → elemSym m v k = 0 := by
  intro m
  induction m with
  | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
  | succ m ihn =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSym]
      rw [ihn _ (k + 1) (by omega), ihn _ k (by omega), mul_zero, add_zero]

private noncomputable def betaCoeff (p q : ℕ) : ℂ :=
  ((Nat.factorial p * Nat.factorial q : ℕ) : ℂ) / ((Nat.factorial (p + q + 1) : ℕ) : ℂ)

private lemma betaCoeff_pascal (p q : ℕ) :
    betaCoeff (p + 1) q + betaCoeff p (q + 1) = betaCoeff p q := by
  unfold betaCoeff
  have h1 : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
  have h2 : p + (q + 1) + 1 = (p + q + 1) + 1 := by omega
  rw [h1, h2]
  have hd1 : ((Nat.factorial (p + q + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : ((Nat.factorial ((p + q + 1) + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf : ((Nat.factorial ((p + q + 1) + 1) : ℕ) : ℂ) =
      (((p + q + 2 : ℕ) : ℂ)) * ((Nat.factorial (p + q + 1) : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfp : ((Nat.factorial (p + 1) : ℕ) : ℂ) = (((p + 1 : ℕ) : ℂ)) * ((Nat.factorial p : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfq : ((Nat.factorial (q + 1) : ℕ) : ℂ) = (((q + 1 : ℕ) : ℂ)) * ((Nat.factorial q : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [← add_div]
  rw [div_eq_div_iff hd2 hd1]
  push_cast
  rw [hf, hfp, hfq]
  push_cast
  ring

private lemma betaSum_shift :
    ∀ (d p q : ℕ) (δ : Fin d → ℂ),
      ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ k) j =
      ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * betaCoeff (p + d - m) (q + m) * elemSym d δ m := by
  intro d
  induction d with
  | zero =>
    intro p q δ
    simp [elemSym]
  | succ d ih =>
    intro p q δ
    set δ' : Fin d → ℂ := fun k => δ k.castSucc
    set a : ℂ := δ (Fin.last d)
    have hsplit :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym (d + 1) (fun k => 1 + δ k) j =
        (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff (p + 1) (q + j) * elemSym d (fun k => 1 + δ' k) j) -
        a * (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p ((q + 1) + j) * elemSym d (fun k => 1 + δ' k) j) := by
      rw [Finset.sum_range_succ']
      have he0 : elemSym (d + 1) (fun k => 1 + δ k) 0 = 1 := rfl
      rw [he0]
      have hterm :
          ∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym (d + 1) (fun k => 1 + δ k) (j + 1) =
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) (j + 1)) -
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ j * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) j) -
          a * (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ j * betaCoeff p ((q + 1) + j) * elemSym d (fun k => 1 + δ' k) j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hqeq : q + (j + 1) = (q + 1) + j := by omega
        rw [hqeq]
        change (-1 : ℂ) ^ (j + 1) * betaCoeff p ((q + 1) + j) *
            (elemSym d (fun k => 1 + δ' k) (j + 1) + (1 + a) * elemSym d (fun k => 1 + δ' k) j) = _
        rw [pow_succ]; ring
      rw [hterm]
      have hshift_back :
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) (j + 1)) +
          (-1 : ℂ) ^ 0 * betaCoeff p (q + 0) * 1 =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j := by
        have hzero : elemSym d (fun k => 1 + δ' k) (d + 1) = 0 :=
          elemSym_eq_zero_of_lt_local d _ (d + 1) (by omega)
        have h1 := Finset.sum_range_succ
          (fun j => (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) (d + 1)
        have h2 := Finset.sum_range_succ'
          (fun j => (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) (d + 1)
        have he0' : elemSym d (fun k => 1 + δ' k) 0 = 1 := by cases d <;> rfl
        rw [hzero, mul_zero, add_zero] at h1
        rw [he0'] at h2
        rw [← h1, h2]
      have hdiff :
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) -
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) j) =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff (p + 1) (q + j) * elemSym d (fun k => 1 + δ' k) j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hp := betaCoeff_pascal p (q + j)
        have hqeq : q + j + 1 = q + (j + 1) := by omega
        rw [hqeq] at hp
        linear_combination (-1 : ℂ) ^ j * elemSym d (fun k => 1 + δ' k) j * (-hp)
      linear_combination hshift_back + hdiff
    rw [hsplit, ih (p + 1) q δ', ih p (q + 1) δ']
    symm
    rw [Finset.sum_range_succ']
    have he0 : elemSym (d + 1) δ 0 = 1 := rfl
    rw [he0]
    have hsplitR :
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + (d + 1) - (m + 1)) (q + (m + 1)) * elemSym (d + 1) δ (m + 1) =
        (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) * elemSym d δ' (m + 1)) -
        a * (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ m * betaCoeff (p + d - m) ((q + 1) + m) * elemSym d δ' m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hi1 : p + (d + 1) - (m + 1) = p + 1 + d - (m + 1) := by omega
      have hi2 : p + (d + 1) - (m + 1) = p + d - m := by omega
      have hq1 : q + (m + 1) = (q + 1) + m := by omega
      rw [hi1]
      have hcoeff_eq : betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) = betaCoeff (p + d - m) ((q + 1) + m) := by
        rw [← hi1, hi2, hq1]
      rw [hcoeff_eq]
      change (-1 : ℂ) ^ (m + 1) * betaCoeff (p + d - m) ((q + 1) + m) *
          (elemSym d δ' (m + 1) + a * elemSym d δ' m) = _
      rw [pow_succ]; ring
    rw [hsplitR]
    have hshiftR :
        (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) * elemSym d δ' (m + 1)) +
        (-1 : ℂ) ^ 0 * betaCoeff (p + (d + 1) - 0) (q + 0) * 1 =
        ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m := by
      have hzero : elemSym d δ' (d + 1) = 0 := elemSym_eq_zero_of_lt_local d δ' (d + 1) (by omega)
      have h1 := Finset.sum_range_succ
        (fun m => (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m) (d + 1)
      have h2 := Finset.sum_range_succ'
        (fun m => (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m) (d + 1)
      have he0' : elemSym d δ' 0 = 1 := by cases d <;> rfl
      rw [hzero, mul_zero, add_zero] at h1
      rw [he0'] at h2
      have h0eq : p + (d + 1) - 0 = p + 1 + d - 0 := by omega
      rw [h0eq, ← h1, h2]
    linear_combination hshiftR

/-- **Exact Shifted Expansion of `n * P1Form n (1 + δ)` (ALL `n ≥ 2`)**:
    Around the unique extremal point `w = (1, ..., 1)`,
      `n * P1Form n (fun k => 1 + δ k) = ∑_{m=0}^{n-2} ((-1)^m / C(n - 1, m)) * elemSym (n - 2) δ m`. -/
theorem n_mul_P1Form_shift {n : ℕ} (hn : 2 ≤ n) (δ : Fin (n - 2) → ℂ) :
    (n : ℂ) * P1Form n (fun k => 1 + δ k) =
      ∑ m ∈ Finset.range (n - 1),
        ((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m := by
  have h1 : P1Form n (fun k => 1 + δ k) =
      ∑ j ∈ Finset.range ((n - 2) + 1),
        (-1 : ℂ) ^ j * betaCoeff 1 (0 + j) * elemSym (n - 2) (fun k => 1 + δ k) j := by
    unfold P1Form symMultiaffine
    apply Finset.sum_congr rfl
    intro j _
    unfold betaCoeff
    simp only [Nat.factorial_one, one_mul, zero_add]
    have hf : ((Nat.factorial (1 + j + 1) : ℕ) : ℂ) =
        (((j + 1) * (j + 2) : ℕ) : ℂ) * ((Nat.factorial j : ℕ) : ℂ) := by
      have hnat : Nat.factorial (1 + j + 1) = ((j + 1) * (j + 2)) * Nat.factorial j := by
        rw [show 1 + j + 1 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast hnat
    have hfj : ((Nat.factorial j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hden : (((j + 1) * (j + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [hf]
    field_simp [hfj, hden]
  rw [h1, betaSum_shift (n - 2) 1 0 δ, Finset.mul_sum]
  have hrange : (n - 2) + 1 = n - 1 := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_le : m ≤ n - 1 := by
    have := Finset.mem_range.mp hm; omega
  unfold betaCoeff
  have hi : 1 + (n - 2) - m = (n - 1) - m := by omega
  have htot : (n - 1) - m + (0 + m) + 1 = n := by omega
  rw [hi, htot, zero_add]
  have hch_fac : Nat.choose (n - 1) m * (Nat.factorial m * Nat.factorial ((n - 1) - m)) =
      Nat.factorial (n - 1) := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hm_le
  have hfn : Nat.factorial n = n * Nat.factorial (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hch_ne : (Nat.choose (n - 1) m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hm_le))
  have hfn_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfn_c : (Nat.factorial n : ℂ) = (n : ℂ) * (Nat.factorial (n - 1) : ℂ) := by exact_mod_cast hfn
  have hch_c : (Nat.choose (n - 1) m : ℂ) * ((Nat.factorial m : ℂ) * (Nat.factorial ((n - 1) - m) : ℂ)) =
      (Nat.factorial (n - 1) : ℂ) := by exact_mod_cast hch_fac
  field_simp [hch_ne, hfn_ne]
  push_cast
  rw [hfn_c, ← hch_c]
  ring

private lemma elemSym_zero (m : ℕ) (v : Fin m → ℂ) : elemSym m v 0 = 1 := by
  cases m <;> rfl

private lemma elemSym_one : ∀ (m : ℕ) (v : Fin m → ℂ), elemSym m v 1 = ∑ i : Fin m, v i := by
  intro m
  induction m with
  | zero => intro v; simp [elemSym]
  | succ m ih =>
    intro v
    rw [Fin.sum_univ_castSucc]
    have he0 : elemSym m (fun i => v i.castSucc) 0 = 1 := by cases m <;> rfl
    change elemSym m (fun i => v i.castSucc) 1 + v (Fin.last m) * elemSym m (fun i => v i.castSucc) 0 = _
    rw [ih, he0, mul_one]

private lemma two_mul_elemSym_two :
    ∀ (m : ℕ) (v : Fin m → ℂ),
      2 * elemSym m v 2 = (∑ i : Fin m, v i) ^ 2 - ∑ i : Fin m, (v i) ^ 2 := by
  intro m
  induction m with
  | zero => intro v; simp [elemSym]
  | succ m ih =>
    intro v
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change 2 * (elemSym m (fun i => v i.castSucc) 2 +
        v (Fin.last m) * elemSym m (fun i => v i.castSucc) 1) = _
    rw [mul_add, ih, elemSym_one]
    ring

private lemma norm_elemSym_le_choose_mul_pow :
    ∀ (m k : ℕ) (v : Fin m → ℂ) {M : ℝ}, 0 ≤ M → (∀ i, ‖v i‖ ≤ M) →
      ‖elemSym m v k‖ ≤ (Nat.choose m k : ℝ) * M ^ k := by
  intro m
  induction m with
  | zero =>
    intro k v M hM _
    cases k with
    | zero => simp [elemSym]
    | succ k => simp [elemSym]
  | succ m ih =>
    intro k v M hM hv
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      change ‖elemSym m (fun i => v i.castSucc) (k + 1) +
          v (Fin.last m) * elemSym m (fun i => v i.castSucc) k‖ ≤ _
      have h1 := ih (k + 1) (fun i => v i.castSucc) hM (fun i => hv i.castSucc)
      have h2 := ih k (fun i => v i.castSucc) hM (fun i => hv i.castSucc)
      have hlast : ‖v (Fin.last m)‖ ≤ M := hv (Fin.last m)
      have hch : (Nat.choose (m + 1) (k + 1) : ℝ) = (Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hch]
      calc ‖elemSym m (fun i => v i.castSucc) (k + 1) +
              v (Fin.last m) * elemSym m (fun i => v i.castSucc) k‖
          ≤ ‖elemSym m (fun i => v i.castSucc) (k + 1)‖ +
              ‖v (Fin.last m)‖ * ‖elemSym m (fun i => v i.castSucc) k‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ (Nat.choose m (k + 1) : ℝ) * M ^ (k + 1) +
              M * ((Nat.choose m k : ℝ) * M ^ k) := by
            gcongr
        _ = ((Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ)) * M ^ (k + 1) := by
            rw [pow_succ]; ring

/-- **Genuine All-`n` Strict Local Minimum Theorem on `P1Form n w` (ALL `n ≥ 3`)**:
    Connects `universal_local_quadratic_lower_bound` directly to `n * P1Form n w` via the exact
    shifted expansion `n_mul_P1Form_shift`. For EVERY degree `n ≥ 3` and EVERY `w : Fin (n - 2) → ℂ`
    in the closed unit polydisk (`∀ k, ‖w k‖ ≤ 1`) within the explicit radius
    `‖w k - 1‖ ≤ 1 / (8 * n^4)`:
      `1 + (n / (2 * (n-1)^2 * (n-2))) * ∑ (Im w_k)^2 + (1 / (2 * (n-1))) * ∑ (Re w_k - 1)^2`
      `≤ ‖n * P1Form n w‖^2`.
    In particular, whenever `∃ k, w k ≠ 1`, strictly `1 / n < ‖P1Form n w‖`. -/
theorem dual_smale_strict_local_minimum {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → ℂ)
    (hdisk : ∀ k : Fin (n - 2), ‖w k‖ ≤ 1)
    (hradius : ∀ k : Fin (n - 2), ‖w k - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4)) :
    1 + ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (w k).im ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, ((w k).re - 1) ^ 2)
      ≤ ‖(n : ℂ) * P1Form n w‖ ^ 2 := by
  set δ : Fin (n - 2) → ℂ := fun k => w k - 1
  have hw_eq : w = fun k => 1 + δ k := by ext k; simp [δ]
  set x : Fin (n - 2) → ℝ := fun k => (δ k).re
  set y : Fin (n - 2) → ℝ := fun k => (δ k).im
  have hx_eq : ∀ k, x k = (w k).re - 1 := fun k => by simp [x, δ]
  have hy_eq : ∀ k, y k = (w k).im := fun k => by simp [y, δ]
  have hdisk_xy : ∀ k, 2 * x k + (x k) ^ 2 + (y k) ^ 2 ≤ 0 := by
    intro k
    have hns : Complex.normSq (w k) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hdisk k, norm_nonneg (w k)]
    rw [Complex.normSq_apply] at hns
    have h1 := hx_eq k; have h2 := hy_eq k
    have hsq : 2 * x k + (x k) ^ 2 + (y k) ^ 2 = (w k).re * (w k).re + (w k).im * (w k).im - 1 := by
      rw [h1, h2]; ring
    linarith [hns, hsq]
  have hx_nonpos : ∀ k, x k ≤ 0 := fun k => by nlinarith [hdisk_xy k, sq_nonneg (x k), sq_nonneg (y k)]
  set ρ : ℝ := 1 / (8 * (n : ℝ) ^ 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_half : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn4 : (3 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn3 4
    linarith
  set S : ℝ := ∑ k : Fin (n - 2), ‖δ k‖ ^ 2
  have hS_xy : S = (∑ k, (x k) ^ 2) + (∑ k, (y k) ^ 2) := by
    dsimp [S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [x, y]; ring
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Exact decomposition n * P1Form n w = 1 + A + B + R3
  have hexp := n_mul_P1Form_shift (by omega : 2 ≤ n) δ
  rw [← hw_eq] at hexp
  set A : ℂ := -(1 / (((n - 1 : ℕ) : ℂ))) * (∑ k : Fin (n - 2), δ k)
  set B : ℂ := (2 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) * elemSym (n - 2) δ 2
  set R3 : ℂ := ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
      ((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m
  have hZ_eq : (n : ℂ) * P1Form n w = 1 + A + B + R3 := by
    rw [hexp]
    have hpart : ∀ f : ℕ → ℂ,
        ∑ m ∈ Finset.range (n - 1), f m =
          (∑ m ∈ (Finset.range (n - 1)).filter (fun m => m < 3), f m) +
          (∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), f m) := by
      intro f
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.range (n - 1)) (fun m => m < 3) f).symm
      rw [h]; congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext m; simp [not_lt]
    rw [hpart]
    congr 1
    -- Evaluate the m < 3 terms (m = 0, 1, and optionally 2 when n ≥ 4)
    by_cases hn3eq : n = 3
    · subst hn3eq
      have hfilt : (Finset.range 2).filter (fun m => m < 3) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
      have he2 : elemSym 1 δ 2 = 0 := elemSym_eq_zero_of_lt_local 1 δ 2 (by omega)
      dsimp [A, B]
      rw [elemSym_zero, elemSym_one, he2]
      norm_num [Nat.choose]
    · have hn4 : 4 ≤ n := by omega
      have hfilt : (Finset.range (n - 1)).filter (fun m => m < 3) = {0, 1, 2} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      rw [elemSym_zero, elemSym_one]
      have hc0 : (Nat.choose (n - 1) 0 : ℂ) = 1 := by simp
      have hc1 : (Nat.choose (n - 1) 1 : ℂ) = ((n - 1 : ℕ) : ℂ) := by simp
      have hc2 : (Nat.choose (n - 1) 2 : ℂ) = (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) / 2 := by
        have hnat : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (n - 1) * (n - 1 - 1) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
          have hsub : n - 1 - 1 = n - 2 := by omega
          rw [hsub] at hdvd ⊢
          exact Nat.mul_div_cancel' hdvd
        have hc : (2 : ℂ) * (Nat.choose (n - 1) 2 : ℂ) = ((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ) := by
          exact_mod_cast hnat
        linear_combination hc / 2
      rw [hc0, hc1, hc2]
      dsimp [A, B]
      have h1ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2ne : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h1ne, h2ne]
      ring
  -- Real & imaginary parts of A and B
  have hA_cast : A = ((-(1 / ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (∑ k : Fin (n - 2), δ k) := by
    dsimp [A]; push_cast; rfl
  have hAre : A.re = (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) := by
    rw [hA_cast, Complex.re_ofReal_mul, Complex.re_sum, Finset.sum_neg_distrib]
    dsimp [x]; ring
  have hAim : A.im = -(1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, y k) := by
    rw [hA_cast, Complex.im_ofReal_mul, Complex.im_sum]
  have hBre : B.re = (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
      (((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) - ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2)) := by
    have hB2 : B = (1 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) *
        ((∑ k : Fin (n - 2), δ k) ^ 2 - ∑ k : Fin (n - 2), (δ k) ^ 2) := by
      dsimp [B]
      rw [← two_mul_elemSym_two]
      ring
    rw [hB2]
    have hcoeff : (1 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) =
        ((1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.re_sum, Complex.im_sum, Finset.sum_sub_distrib]
    dsimp [x, y]; ring
  -- Nonnegativity of (∑ x_k)^2 - ∑ x_k^2 since all x_k ≤ 0
  have hx_cross_nn : 0 ≤ (∑ k : Fin (n - 2), x k) ^ 2 - ∑ k : Fin (n - 2), (x k) ^ 2 := by
    have hsum_sq : (∑ k : Fin (n - 2), x k) ^ 2 =
        (∑ k : Fin (n - 2), (x k) ^ 2) +
        ∑ i : Fin (n - 2), ∑ j ∈ Finset.univ.erase i, x i * x j := by
      rw [sq, Finset.sum_mul]
      conv_lhs => arg 2; ext i; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    have hnn : 0 ≤ ∑ i : Fin (n - 2), ∑ j ∈ Finset.univ.erase i, x i * x j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg_of_nonpos_of_nonpos (hx_nonpos i) (hx_nonpos j)))
    linarith only [hsum_sq, hnn]
  -- Norm bounds on A, B, R3
  have hM_le_S : ∀ k : Fin (n - 2), ‖δ k‖ ^ 2 ≤ S := fun k =>
    Finset.single_le_sum (fun i _ => sq_nonneg ‖δ i‖) (Finset.mem_univ k)
  have hA_norm : ‖A‖ ≤ (n : ℝ) * ρ := by
    dsimp [A]
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ k : Fin (n - 2), δ k‖ ≤ ((n - 2 : ℕ) : ℝ) * ρ := by
      calc ‖∑ k : Fin (n - 2), δ k‖ ≤ ∑ k : Fin (n - 2), ‖δ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n - 2), ρ := Finset.sum_le_sum (fun k _ => hradius k)
        _ = ((n - 2 : ℕ) : ℝ) * ρ := by simp
    have h1 : (1 / ((n - 1 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * ρ) ≤ (n : ℝ) * ρ := by
      have hle : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by
        have h1_le_n : 1 ≤ n - 1 := by omega
        have h2_le_n : n - 2 ≤ n := by omega
        have hnat : n - 2 ≤ (n - 1) * n := le_trans h2_le_n (Nat.le_mul_of_pos_left n h1_le_n)
        exact_mod_cast hnat
      rw [div_mul_eq_mul_div, div_le_iff₀ h1_pos]
      nlinarith only [hle, hρ_pos]
    calc 1 / ((n - 1 : ℕ) : ℝ) * ‖∑ k : Fin (n - 2), δ k‖
        ≤ 1 / ((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * ρ) := by gcongr
      _ ≤ (n : ℝ) * ρ := h1
  have hB_norm : ‖B‖ ≤ (n : ℝ) * S := by
    dsimp [B]
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hsum_cs : (∑ k : Fin (n - 2), ‖δ k‖) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * S := by
      have hnn : (0 : ℝ) ≤ ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (‖δ i‖ - ‖δ j‖) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hexp_cs : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (‖δ i‖ - ‖δ j‖) ^ 2 =
          2 * (((n - 2 : ℕ) : ℝ) * S - (∑ k : Fin (n - 2), ‖δ k‖) ^ 2) := by
        have h2 : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), 2 * ‖δ i‖ * ‖δ j‖ =
            2 * (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
        dsimp [S]; ring
      linarith only [hnn, hexp_cs]
    have he2 : ‖elemSym (n - 2) δ 2‖ ≤ ((n - 2 : ℕ) : ℝ) * S := by
      have h2 := congrArg (fun z : ℂ => ‖z‖) (two_mul_elemSym_two (n - 2) δ)
      rw [norm_mul, Complex.norm_ofNat] at h2
      have htri : ‖(∑ i : Fin (n - 2), δ i) ^ 2 - ∑ i : Fin (n - 2), (δ i) ^ 2‖ ≤
          (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + S := by
        calc _ ≤ ‖(∑ i : Fin (n - 2), δ i) ^ 2‖ + ‖∑ i : Fin (n - 2), (δ i) ^ 2‖ := norm_sub_le _ _
          _ ≤ (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + ∑ i : Fin (n - 2), ‖(δ i) ^ 2‖ := by
              rw [norm_pow]
              exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (norm_sum_le _ _)
          _ = (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + S := by simp [S, norm_pow]
      have hge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
      nlinarith only [h2, htri, hsum_cs, hge1, hS_nonneg]
    have hcoeff_le : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) ≤ (n : ℝ) * S := by
      have hsimpl : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) =
          (2 / ((n - 1 : ℕ) : ℝ)) * S := by field_simp [ne_of_gt h1_pos, ne_of_gt h2_pos]
      rw [hsimpl]
      have h2le : 2 / ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ h1_pos]
        have h1ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
        nlinarith only [hn3, h1ge2]
      exact mul_le_mul_of_nonneg_right h2le hS_nonneg
    calc 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ‖elemSym (n - 2) δ 2‖
        ≤ 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) := by gcongr
      _ ≤ (n : ℝ) * S := hcoeff_le
  have hR3_norm : ‖R3‖ ≤ 2 * ρ * S := by
    set M : ℝ := Real.sqrt S
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg S
    have hM_sq : M ^ 2 = S := Real.sq_sqrt hS_nonneg
    have hδ_le_M : ∀ k : Fin (n - 2), ‖δ k‖ ≤ M := by
      intro k
      have hk := hM_le_S k
      calc ‖δ k‖ = Real.sqrt (‖δ k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt S := Real.sqrt_le_sqrt hk
    -- Also every ‖δ k‖ ≤ min(M, ρ)
    set M' : ℝ := min M ρ
    have hM'_nn : 0 ≤ M' := le_min hM_nn (le_of_lt hρ_pos)
    have hδ_le_M' : ∀ k : Fin (n - 2), ‖δ k‖ ≤ M' := fun k => le_min (hδ_le_M k) (hradius k)
    have hterm_R3 : ∀ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
        ‖((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m‖ ≤
          ρ ^ (m - 2) * S := by
      intro m hm
      have hm_lt : m < n - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hm_ge3 : 3 ≤ m := (Finset.mem_filter.mp hm).2
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have hne := norm_elemSym_le_choose_mul_pow (n - 2) m δ hM'_nn hδ_le_M'
      have hch_le : (Nat.choose (n - 2) m : ℝ) ≤ (Nat.choose (n - 1) m : ℝ) := by
        exact_mod_cast Nat.choose_le_choose m (by omega : n - 2 ≤ n - 1)
      have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) m : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : m ≤ n - 1)
      have hpow : M' ^ m ≤ ρ ^ (m - 2) * S := by
        have hm_eq : m = (m - 2) + 2 := by omega
        rw [hm_eq, pow_add]
        have h1 : M' ^ (m - 2) ≤ ρ ^ (m - 2) := pow_le_pow_left₀ hM'_nn (min_le_right M ρ) _
        have h2 : M' ^ 2 ≤ S := by
          rw [← hM_sq]; exact pow_le_pow_left₀ hM'_nn (min_le_left M ρ) 2
        exact mul_le_mul h1 h2 (sq_nonneg M') (pow_nonneg (le_of_lt hρ_pos) _)
      calc 1 / (Nat.choose (n - 1) m : ℝ) * ‖elemSym (n - 2) δ m‖
          ≤ 1 / (Nat.choose (n - 1) m : ℝ) * ((Nat.choose (n - 2) m : ℝ) * M' ^ m) := by gcongr
        _ ≤ 1 / (Nat.choose (n - 1) m : ℝ) * ((Nat.choose (n - 1) m : ℝ) * M' ^ m) := by gcongr
        _ = M' ^ m := by field_simp [ne_of_gt hch_pos]
        _ ≤ ρ ^ (m - 2) * S := hpow
    calc ‖R3‖
        ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
            ‖((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), ρ ^ (m - 2) * S :=
            Finset.sum_le_sum hterm_R3
      _ ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (ρ * (1 / 2 : ℝ) ^ (m - 3)) * S := by
            apply Finset.sum_le_sum
            intro m hm
            have hm3 : 3 ≤ m := (Finset.mem_filter.mp hm).2
            have hm_eq : m - 2 = (m - 3) + 1 := by omega
            rw [hm_eq, pow_succ]
            have h1 : ρ ^ (m - 3) ≤ (1 / 2 : ℝ) ^ (m - 3) := pow_le_pow_left₀ (le_of_lt hρ_pos) hρ_half _
            have h2 : ρ ^ (m - 3) * ρ ≤ (1 / 2 : ℝ) ^ (m - 3) * ρ :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hρ_pos)
            have h3 : ρ ^ (m - 3) * ρ * S ≤ ((1 / 2 : ℝ) ^ (m - 3) * ρ) * S :=
              mul_le_mul_of_nonneg_right h2 hS_nonneg
            linarith only [h3]
      _ ≤ 2 * ρ * S := by
            have hsub : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (ρ * (1 / 2 : ℝ) ^ (m - 3)) * S =
                ρ * S * ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [hsub]
            have hgeom : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) ≤ 2 := by
              have hbij : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) =
                    ∑ j ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_nbij (fun m => m - 3) ?_ ?_ ?_ ?_
                · intro m hm
                  simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
                · intro m1 hm1 m2 hm2 heq
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
                  dsimp only at heq; omega
                · intro j hj
                  refine ⟨j + 3, ?_, by dsimp only; omega⟩
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
                · intro _ _; rfl
              rw [hbij, geom_sum_eq (by norm_num)]
              have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 4) := by positivity
              have heq : ((1 / 2 : ℝ) ^ (n - 4) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n - 4) := by ring
              linarith only [hpos, heq]
            have hρS : 0 ≤ ρ * S := mul_nonneg (le_of_lt hρ_pos) hS_nonneg
            nlinarith only [hgeom, hρS]
  -- Assemble ‖1 + A + B + R3‖^2 ≥ 1 + Q(x,y) + error ≥ 1 + Q(x,y)/2!
  set Q : ℝ := (2 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) -
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ) ^ 2) * (∑ k, y k) ^ 2
  have hQ_lb := universal_local_quadratic_lower_bound hn x y hdisk_xy
  have hQ_S : (1 / (n : ℝ) ^ 2) * S ≤ Q := by
    have h1le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
    have h2le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 2)
    have hc1 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [h1_pos, h1le]
      have hmul : ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul hsq h2le (le_of_lt h2_pos) (sq_nonneg _)
      linarith only [hmul]
    have hc2 : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) h1_pos]
      nlinarith only [hn3, h1le]
    rw [hS_xy]
    have hxnn : 0 ≤ ∑ k, (x k) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hynn : 0 ≤ ∑ k, (y k) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hc1 hynn
    have h2 := mul_le_mul_of_nonneg_right hc2 hxnn
    linarith only [hQ_lb, h1, h2]
  have hZ_norm_sq : ‖(n : ℂ) * P1Form n w‖ ^ 2 =
      1 + 2 * A.re + A.re ^ 2 + A.im ^ 2 + 2 * B.re + 2 * R3.re +
      2 * (A.re * (B + R3).re + A.im * (B + R3).im) + ‖B + R3‖ ^ 2 := by
    rw [hZ_eq]
    have h1 : ‖1 + A + B + R3‖ ^ 2 = (1 + A + (B + R3)).re ^ 2 + (1 + A + (B + R3)).im ^ 2 := by
      rw [show 1 + A + B + R3 = 1 + A + (B + R3) by ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖B + R3‖ ^ 2 = (B + R3).re ^ 2 + (B + R3).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, h2]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hQ_match : Q ≤ 2 * A.re + A.im ^ 2 + 2 * B.re := by
    rw [hAre, hAim, hBre]
    dsimp [Q]
    have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := mul_pos h1_pos h2_pos
    have hx_term : 0 ≤ (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
        ((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden_pos)) hx_cross_nn
    have hid : 2 * (1 / ((n - 1 : ℕ) : ℝ) * ∑ k, -x k) + (-(1 / ((n - 1 : ℕ) : ℝ)) * ∑ k, y k) ^ 2 +
        2 * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) *
          (((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) - ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2))) -
        (2 / ((n - 1 : ℕ) : ℝ) * ∑ k, -x k -
          2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
          1 / ((n - 1 : ℕ) : ℝ) ^ 2 * (∑ k, y k) ^ 2) =
        2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) := by ring
    linarith only [hx_term, hid]
  have hR3_re : -(2 * ρ * S) ≤ R3.re := by
    have h1 := le_trans (Complex.abs_re_le_norm R3) hR3_norm
    linarith only [(abs_le.mp h1).1]
  have hcross : -(2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S)) ≤
      2 * (A.re * (B + R3).re + A.im * (B + R3).im) := by
    have hre_eq : (A * starRingEnd ℂ (B + R3)).re = A.re * (B + R3).re + A.im * (B + R3).im := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hprod : |A.re * (B + R3).re + A.im * (B + R3).im| ≤ ‖A‖ * ‖B + R3‖ := by
      rw [← hre_eq]
      calc |(A * starRingEnd ℂ (B + R3)).re| ≤ ‖A * starRingEnd ℂ (B + R3)‖ := Complex.abs_re_le_norm _
        _ = ‖A‖ * ‖B + R3‖ := by rw [norm_mul, Complex.norm_conj]
    have hBR : ‖B + R3‖ ≤ (n : ℝ) * S + 2 * ρ * S :=
      le_trans (norm_add_le B R3) (add_le_add hB_norm hR3_norm)
    have hmul : ‖A‖ * ‖B + R3‖ ≤ (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) :=
      mul_le_mul hA_norm hBR (norm_nonneg _) (by positivity)
    linarith only [(abs_le.mp (le_trans hprod hmul)).1]
  -- Show total error magnitude ≤ (1 / (2 * n^2)) * S ≤ Q / 2
  have herr_le : 4 * ρ * S + 2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) ≤ (1 / (2 * (n : ℝ) ^ 2)) * S := by
    have hcoef : 4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
      have h1 : 4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ) ≤ 4 * (n : ℝ) ^ 2 * ρ := by
        have hstep : 4 + 2 * (n : ℝ) * ((n : ℝ) + 2 * ρ) ≤ 4 * (n : ℝ) ^ 2 := by
          nlinarith only [hρ_pos, hρ_half, hn3]
        nlinarith only [hstep, hρ_pos]
      have h2 : 4 * (n : ℝ) ^ 2 * ρ = 1 / (2 * (n : ℝ) ^ 2) := by
        dsimp [ρ]; field_simp [ne_of_gt hn_pos]; ring
      linarith only [h1, h2]
    have hfac : 4 * ρ * S + 2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) =
        (4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ)) * S := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hcoef hS_nonneg
  have hQ_half : Q / 2 ≤ ‖(n : ℂ) * P1Form n w‖ ^ 2 - 1 := by
    rw [hZ_norm_sq]
    have hnn1 : 0 ≤ A.re ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖B + R3‖ ^ 2 := sq_nonneg _
    have hQ_S_half : (1 / (2 * (n : ℝ) ^ 2)) * S ≤ Q / 2 := by
      have hhalf : (1 / (2 * (n : ℝ) ^ 2)) * S = ((1 / (n : ℝ) ^ 2) * S) / 2 := by ring
      linarith only [hQ_S, hhalf]
    linarith only [hQ_match, hR3_re, hcross, herr_le, hQ_S_half, hnn1, hnn2]
  have hsum_x : (∑ k, ((w k).re - 1) ^ 2) = ∑ k, (x k) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by rw [hx_eq k])
  have hsum_y : (∑ k, (w k).im ^ 2) = ∑ k, (y k) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by rw [hy_eq k])
  rw [hsum_x, hsum_y]
  have hhalve :
      ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, (x k) ^ 2) =
      (((n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
        (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (x k) ^ 2)) / 2 := by ring
  linarith only [hQ_half, hQ_lb, hhalve]

/-- Strict-inequality corollary of `dual_smale_strict_local_minimum`:
    for every `n ≥ 3` and every `w ≠ (1, ..., 1)` in the closed unit polydisk within radius
    `1 / (8 * n^4)` of `(1, ..., 1)`, we have strictly `1 / n < ‖P1Form n w‖`. -/
theorem dual_smale_strict_local_minimum_strict {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → ℂ)
    (hdisk : ∀ k : Fin (n - 2), ‖w k‖ ≤ 1)
    (hradius : ∀ k : Fin (n - 2), ‖w k - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4))
    (hne : ∃ k : Fin (n - 2), w k ≠ 1) :
    1 / (n : ℝ) < ‖P1Form n w‖ := by
  have hlb := dual_smale_strict_local_minimum hn w hdisk hradius
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  rcases hne with ⟨k0, hk0⟩
  have hpos_term :
      0 < ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (w k).im ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, ((w k).re - 1) ^ 2) := by
    have hre_or_im : (w k0).re - 1 ≠ 0 ∨ (w k0).im ≠ 0 := by
      by_contra h
      push Not at h
      apply hk0
      apply Complex.ext
      · simp [sub_eq_zero.mp h.1]
      · simp [h.2]
    have hsum_re_nn : 0 ≤ ∑ k, ((w k).re - 1) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum_im_nn : 0 ≤ ∑ k, (w k).im ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hc1 : 0 < (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ)) := by positivity
    have hc2 : 0 < 1 / (2 * ((n - 1 : ℕ) : ℝ)) := by positivity
    rcases hre_or_im with hre | him
    · have h1 : 0 < ((w k0).re - 1) ^ 2 := sq_pos_of_ne_zero hre
      have h2 : ((w k0).re - 1) ^ 2 ≤ ∑ k, ((w k).re - 1) ^ 2 :=
        Finset.single_le_sum (f := fun k => ((w k).re - 1) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
      nlinarith only [h1, h2, hsum_im_nn, hc1, hc2]
    · have h1 : 0 < (w k0).im ^ 2 := sq_pos_of_ne_zero him
      have h2 : (w k0).im ^ 2 ≤ ∑ k, (w k).im ^ 2 :=
        Finset.single_le_sum (f := fun k => (w k).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
      nlinarith only [h1, h2, hsum_re_nn, hc1, hc2]
  have hgt1 : 1 < ‖(n : ℂ) * P1Form n w‖ ^ 2 := by linarith
  have hgt_lin : 1 < ‖(n : ℂ) * P1Form n w‖ := by nlinarith [norm_nonneg ((n : ℂ) * P1Form n w)]
  rw [norm_mul, Complex.norm_natCast] at hgt_lin
  rw [div_lt_iff₀ hn_pos]
  linarith

end DualSmale
