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

end DualSmale
