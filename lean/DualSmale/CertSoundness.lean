/-
  DualSmale/CertSoundness.lean

  Complete formal soundness proofs for all computable certificate checkers in
  `DualSmale/CertWrappers.lean`, connecting pure-integer `by decide` certificates
  directly to the exact complex-analytic inequalities for Dual Smale `n = 8`:
    * Part 1: Box geometry, `InCplus`/`InCminus`, and fixed-point error bounds.
    * Part 2: Stage 0 (`‖a - 1‖ ≤ 1/20`), Stage 1b (`‖w_k‖ ≤ 183/200`),
              Double-crit (`w_1 = w_2 = 1, w_3 ∈ C_+`), Stage 1c (`a ∈ D \ C_+`).
    * Part 3: Two-Variable GWS (`buildP1Int`, `buildP2Int`, `checkTwoVarLeaf`,
              `checkTwoVarTree`) covering Stage 2 (`C_+ × C_-`) and Stage 3 (`C_+ × C_+`).
-/

import DualSmale.CertWrappers

open scoped BigOperators
open Complex Metric Set

namespace DualSmale

private lemma int_cast_nn {n : Int} (h : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
private lemma S_pos_Int : (0 : Int) < S := by unfold S; omega

lemma GInt.toScaled_re (g : GInt) : g.toScaled.re = (g.re : ℝ) / (S : ℝ) := by
  simp [GInt.toScaled, GInt.toComplex, Complex.div_ofReal_re]

lemma GInt.toScaled_im (g : GInt) : g.toScaled.im = (g.im : ℝ) / (S : ℝ) := by
  simp [GInt.toScaled, GInt.toComplex, Complex.div_ofReal_im]

-- ============================================================================
-- PART 1: BOX GEOMETRY, DANGER CAP `C_+`, AND FIXED-POINT ERROR BOUNDS
-- ============================================================================

/-- Complex box `[x - hx, x + hx]/S × [y - hy, y + hy]/S`. -/
def InBox (x y hx hy : Int) (w : ℂ) : Prop :=
  ((x - hx : Int) : ℝ) / (S : ℝ) ≤ w.re ∧ w.re ≤ ((x + hx : Int) : ℝ) / (S : ℝ) ∧
  ((y - hy : Int) : ℝ) / (S : ℝ) ≤ w.im ∧ w.im ≤ ((y + hy : Int) : ℝ) / (S : ℝ)

/-- Dyadic upper danger cap `C_+` (exact integer inequalities scaled by `S = 2^20`). -/
def InCplus (w : ℂ) : Prop :=
  ‖w‖ ≤ 1 ∧
  (442368 : ℝ) / (S : ℝ) ≤ w.im ∧
  (-901120 : ℝ) / (S : ℝ) ≤ w.re ∧
  w.re ≤ (933888 : ℝ) / (S : ℝ) ∧
  w.re - w.im ≤ (409600 : ℝ) / (S : ℝ) ∧
  -w.re - w.im ≤ (311296 : ℝ) / (S : ℝ)

/-- Lower danger cap `C_- = conj(C_+)`. -/
def InCminus (w : ℂ) : Prop := InCplus (starRingEnd ℂ w)

lemma inCplus_ne_zero {w : ℂ} (h : InCplus w) : w ≠ 0 := by
  intro h0
  have him := h.2.1
  rw [h0, Complex.zero_im] at him
  have hS := S_pos_R
  have : (0 : ℝ) < (442368 : ℝ) / (S : ℝ) := by positivity
  linarith

lemma inCminus_ne_zero {w : ℂ} (h : InCminus w) : w ≠ 0 := by
  intro h0
  have := inCplus_ne_zero h
  rw [h0, map_zero] at this
  exact this rfl

lemma inCplus_in_rootBox {w : ℂ} (h : InCplus w) : InBox 16384 745472 917504 303104 w := by
  have him_le : w.im ≤ 1 := by
    have := (abs_le.mp ((Complex.abs_im_le_norm w).trans h.1)).2; exact this
  have hS : (S : ℝ) = 1048576 := by unfold S; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.2.2.1; rw [hS] at this ⊢; push_cast; linarith
  · have := h.2.2.2.1; rw [hS] at this ⊢; push_cast; linarith
  · have := h.2.1; rw [hS] at this ⊢; push_cast; linarith
  · rw [hS]; push_cast; linarith

lemma inCminus_in_rootBox {w : ℂ} (h : InCminus w) : InBox 16384 (-745472) 917504 303104 w := by
  have hc := inCplus_in_rootBox h
  simp only [InBox, Complex.conj_re, Complex.conj_im] at hc ⊢
  have hS : (S : ℝ) = 1048576 := by unfold S; norm_num
  rw [hS] at hc ⊢; push_cast at hc ⊢
  exact ⟨hc.1, hc.2.1, by linarith, by linarith⟩

lemma inBox_splitX {x y hx hy nh : Int} {w : ℂ} (hw : InBox x y hx hy w) (heq : 2 * nh = hx) :
    InBox (x - nh) y nh hy w ∨ InBox (x + nh) y nh hy w := by
  have hS := S_pos_R
  rcases le_or_gt w.re ((x : ℝ) / (S : ℝ)) with hle | hgt
  · left
    refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩
    · have : ((x - nh - nh : Int) : ℝ) = ((x - hx : Int) : ℝ) := by exact_mod_cast (by omega : x - nh - nh = x - hx)
      rw [this]; exact hw.1
    · have : ((x - nh + nh : Int) : ℝ) = (x : ℝ) := by exact_mod_cast (by omega : x - nh + nh = x)
      rw [this]; exact hle
  · right
    refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩
    · have : ((x + nh - nh : Int) : ℝ) = (x : ℝ) := by exact_mod_cast (by omega : x + nh - nh = x)
      rw [this]; exact le_of_lt hgt
    · have : ((x + nh + nh : Int) : ℝ) = ((x + hx : Int) : ℝ) := by exact_mod_cast (by omega : x + nh + nh = x + hx)
      rw [this]; exact hw.2.1

lemma inBox_splitY {x y hx hy nh : Int} {w : ℂ} (hw : InBox x y hx hy w) (heq : 2 * nh = hy) :
    InBox x (y - nh) hx nh w ∨ InBox x (y + nh) hx nh w := by
  rcases le_or_gt w.im ((y : ℝ) / (S : ℝ)) with hle | hgt
  · left
    refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((y - nh - nh : Int) : ℝ) = ((y - hy : Int) : ℝ) := by exact_mod_cast (by omega : y - nh - nh = y - hy)
      rw [this]; exact hw.2.2.1
    · have : ((y - nh + nh : Int) : ℝ) = (y : ℝ) := by exact_mod_cast (by omega : y - nh + nh = y)
      rw [this]; exact hle
  · right
    refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((y + nh - nh : Int) : ℝ) = (y : ℝ) := by exact_mod_cast (by omega : y + nh - nh = y)
      rw [this]; exact le_of_lt hgt
    · have : ((y + nh + nh : Int) : ℝ) = ((y + hy : Int) : ℝ) := by exact_mod_cast (by omega : y + nh + nh = y + hy)
      rw [this]; exact hw.2.2.2

lemma inBox_dw_bounds {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hok : (normUpperChecked ⟨hx, hy⟩).1 = true) :
    let dw := w - (⟨x, y⟩ : GInt).toScaled
    |dw.re| ≤ (hx : ℝ) / (S : ℝ) ∧ |dw.im| ≤ (hy : ℝ) / (S : ℝ) ∧
    ‖dw‖ ≤ ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) / (S : ℝ) := by
  intro dw
  have hS := S_pos_R
  have hdre : dw.re = w.re - (x : ℝ) / (S : ℝ) := by
    simp [dw, GInt.toScaled, GInt.toComplex, Complex.div_ofReal_re]
  have hdim : dw.im = w.im - (y : ℝ) / (S : ℝ) := by
    simp [dw, GInt.toScaled, GInt.toComplex, Complex.div_ofReal_im]
  have hre_abs : |dw.re| ≤ (hx : ℝ) / (S : ℝ) := by
    rw [hdre, abs_le]
    have h1 := hw.1; have h2 := hw.2.1
    push_cast at h1 h2
    rw [sub_div] at h1; rw [add_div] at h2
    constructor <;> linarith
  have him_abs : |dw.im| ≤ (hy : ℝ) / (S : ℝ) := by
    rw [hdim, abs_le]
    have h1 := hw.2.2.1; have h2 := hw.2.2.2
    push_cast at h1 h2
    rw [sub_div] at h1; rw [add_div] at h2
    constructor <;> linarith
  refine ⟨hre_abs, him_abs, ?_⟩
  have hn := normUpperChecked_sound hok rfl
  have hsq : ‖dw‖ ^ 2 ≤ (((normUpperChecked ⟨hx, hy⟩).2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_pow]
    have h1 : dw.re * dw.re ≤ ((hx : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp hre_abs]
    have h2 : dw.im * dw.im ≤ ((hy : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [abs_le.mp him_abs]
    have h3 : (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 ≤ ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) ^ 2 := by
      have hg : ‖(⟨hx, hy⟩ : GInt).toComplex‖ ^ 2 = (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
        rw [← GInt.normSq_toReal]; simp [GInt.normSq]; push_cast; ring
      nlinarith [hn.1, hn.2, norm_nonneg (⟨hx, hy⟩ : GInt).toComplex]
    have hsum : ((hx : ℝ) / (S : ℝ)) ^ 2 + ((hy : ℝ) / (S : ℝ)) ^ 2 =
        ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) / (S : ℝ) ^ 2 := by ring
    have hdiv : ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) / (S : ℝ) ^ 2 ≤
        ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) ^ 2 / (S : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h3 (sq_nonneg _)
    linarith
  have hrnn : 0 ≤ ((normUpperChecked ⟨hx, hy⟩).2 : ℝ) / (S : ℝ) := div_nonneg hn.2 (le_of_lt hS)
  nlinarith [norm_nonneg dw]

private lemma interval_min_abs_le {lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) / (S : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ) / (S : ℝ)) :
    0 ≤ ((if lo <= 0 && 0 <= hi then (0 : Int)
          else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) ∧
    ((if lo <= 0 && 0 <= hi then (0 : Int)
      else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) ≤ |t| := by
  have hS := S_pos_R
  set m : Int := if lo <= 0 && 0 <= hi then 0
                 else min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs)
  by_cases h0 : lo ≤ 0 ∧ 0 ≤ hi
  · have hm : m = 0 := by simp [m, h0]
    rw [hm]; simp [abs_nonneg]
  · have hm : m = min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) := by
      dsimp only [m]; simp only [Bool.and_eq_true, decide_eq_true_eq, h0, ↓reduceIte]
    have hmnn : (0 : ℝ) ≤ (m : ℝ) := by
      rw [hm]; apply int_cast_nn; exact le_min (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    refine ⟨hmnn, ?_⟩
    rw [hm]
    have hcases : 0 < lo ∨ hi < 0 := by omega
    rcases hcases with hpos | hneg
    · have hlo_abs : (Int.ofNat lo.natAbs : Int) = lo := by
        cases lo with | ofNat n => rfl | negSucc n => omega
      have hle : (min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) ≤ lo := by
        calc _ ≤ Int.ofNat lo.natAbs := min_le_left _ _
          _ = lo := hlo_abs
      have h1 : ((min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) ≤ (lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (le_of_lt hS)
      exact h1.trans (hlo.trans (le_abs_self t))
    · have hhi_abs : (Int.ofNat hi.natAbs : Int) = -hi := by
        cases hi with
        | ofNat n => exfalso; exact not_lt_of_ge (Int.natCast_nonneg n) hneg
        | negSucc n => rfl
      have hle : (min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) ≤ -hi := by
        calc _ ≤ Int.ofNat hi.natAbs := min_le_right _ _
          _ = -hi := hhi_abs
      have h1 : ((min (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) ≤ ((-hi : Int) : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr hle) (le_of_lt hS)
      have h2 : ((-hi : Int) : ℝ) / (S : ℝ) ≤ -t := by push_cast; rw [neg_div]; linarith
      exact h1.trans (h2.trans (neg_le_abs t))

lemma interval_max_abs_ge {lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) / (S : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ) / (S : ℝ)) :
    |t| ≤ ((max (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs) : Int) : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  set m : Int := max (Int.ofNat lo.natAbs) (Int.ofNat hi.natAbs)
  have h1 : -(m : ℝ) ≤ (lo : ℝ) := by
    have : -m ≤ lo := by
      have hml : (Int.ofNat lo.natAbs : Int) ≤ m := le_max_left _ _
      have hlo_ge : -(Int.ofNat lo.natAbs : Int) ≤ lo := by
        cases lo with
        | ofNat n => dsimp [Int.natAbs]; omega
        | negSucc n => dsimp [Int.natAbs]; omega
      omega
    exact_mod_cast this
  have h2 : (hi : ℝ) ≤ (m : ℝ) := by
    have : hi ≤ m := by
      have hmr : (Int.ofNat hi.natAbs : Int) ≤ m := le_max_right _ _
      have hhi_le : hi ≤ (Int.ofNat hi.natAbs : Int) := by
        cases hi with
        | ofNat n => dsimp [Int.natAbs]; omega
        | negSucc n => dsimp [Int.natAbs]; omega
      omega
    exact_mod_cast this
  rw [abs_le]
  constructor
  · calc -((m : ℝ) / (S : ℝ)) = (-(m : ℝ)) / (S : ℝ) := by ring
      _ ≤ (lo : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ ≤ t := hlo
  · exact hhi.trans (div_le_div_of_nonneg_right h2 (le_of_lt hS))

lemma boxRminSq_le {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) :
    (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hS := S_pos_R
  set mx : Int := if x - hx <= 0 && 0 <= x + hx then 0
                  else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := if y - hy <= 0 && 0 <= y + hy then 0
                  else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  have hx' : 0 ≤ (mx : ℝ) ∧ (mx : ℝ) / (S : ℝ) ≤ |w.re| := interval_min_abs_le hw.1 hw.2.1
  have hy' : 0 ≤ (my : ℝ) ∧ (my : ℝ) / (S : ℝ) ≤ |w.im| := interval_min_abs_le hw.2.2.1 hw.2.2.2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hdef : (boxRminSq x y hx hy : ℝ) = (mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ) := by
    change ((mx * mx + my * my : Int) : ℝ) = _
    push_cast; rfl
  rw [hdef]
  have hsqx : ((mx : ℝ) / (S : ℝ)) ^ 2 ≤ w.re * w.re := by
    have h1 := hx'.2; have h2 := div_nonneg hx'.1 (le_of_lt hS)
    have hsq : |w.re| ^ 2 = w.re * w.re := by rw [sq_abs, sq]
    nlinarith
  have hsqy : ((my : ℝ) / (S : ℝ)) ^ 2 ≤ w.im * w.im := by
    have h1 := hy'.2; have h2 := div_nonneg hy'.1 (le_of_lt hS)
    have hsq : |w.im| ^ 2 = w.im * w.im := by rw [sq_abs, sq]
    nlinarith
  have hsum : ((mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ)) / (S : ℝ) ^ 2 =
      ((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2 := by ring
  linarith

lemma boxRmaxSq_ge {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w) (hwn : ‖w‖ ≤ 1) :
    ‖w‖ ^ 2 ≤ (boxRmaxSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
  have hS := S_pos_R
  set mx : Int := max (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  have hx' : |w.re| ≤ (mx : ℝ) / (S : ℝ) := interval_max_abs_ge hw.1 hw.2.1
  have hy' : |w.im| ≤ (my : ℝ) / (S : ℝ) := interval_max_abs_ge hw.2.2.1 hw.2.2.2
  have hdef : boxRmaxSq x y hx hy = min (S * S) (mx * mx + my * my) := rfl
  rw [hdef]
  rcases le_total (S * S) (mx * mx + my * my) with hle | hge
  · rw [min_eq_left hle]; push_cast
    have : ((S : ℝ) * (S : ℝ)) / (S : ℝ) ^ 2 = 1 := by field_simp [ne_of_gt hS]
    rw [this]; nlinarith [norm_nonneg w]
  · rw [min_eq_right hge]; push_cast
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsqx : w.re * w.re ≤ ((mx : ℝ) / (S : ℝ)) ^ 2 := by
      have hsq : |w.re| ^ 2 = w.re * w.re := by rw [sq_abs, sq]
      nlinarith [abs_nonneg w.re]
    have hsqy : w.im * w.im ≤ ((my : ℝ) / (S : ℝ)) ^ 2 := by
      have hsq : |w.im| ^ 2 = w.im * w.im := by rw [sq_abs, sq]
      nlinarith [abs_nonneg w.im]
    have hsum : ((mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ)) / (S : ℝ) ^ 2 =
        ((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2 := by ring
    linarith

lemma rminLbChecked_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hok : (rminLbChecked x y hx hy).1 = true) :
    0 ≤ ((rminLbChecked x y hx hy).2 : ℝ) ∧
    ((rminLbChecked x y hx hy).2 : ℝ) / (S : ℝ) ≤ ‖w‖ := by
  have hS := S_pos_R
  have hmin0 := boxRminSq_le hw
  unfold rminLbChecked at hok ⊢
  dsimp only at hok ⊢
  set mx : Int := if x - hx <= 0 && 0 <= x + hx then 0
                  else min (Int.ofNat (x - hx).natAbs) (Int.ofNat (x + hx).natAbs)
  set my : Int := if y - hy <= 0 && 0 <= y + hy then 0
                  else min (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
  set n : Int := mx * mx + my * my
  have hmin : (n : ℝ) / (S : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by simpa [boxRminSq, mx, my, n] using hmin0
  by_cases hn : n ≤ 0
  · rw [if_pos hn]; simp [norm_nonneg]
  · rw [if_neg hn] at hok ⊢
    set x0 : Int := mx + my
    by_cases hx0 : x0 ≤ 0
    · rw [if_pos hx0] at hok; simp at hok
    · rw [if_neg hx0] at hok ⊢
      set x1 : Int := (x0 + n / x0) / 2
      set x2 : Int := if x1 <= 0 then 1 else (x1 + n / x1) / 2
      set x3 : Int := if x2 <= 0 then 1 else (x2 + n / x2) / 2
      set r : Int := if x3 * x3 > n then (if (x3 - 1) * (x3 - 1) > n then x3 - 2 else x3 - 1) else x3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hrnn : (0 : ℝ) ≤ (r : ℝ) := int_cast_nn hok.1
      refine ⟨hrnn, ?_⟩
      have hsq : ((r : ℝ) / (S : ℝ)) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [div_pow]
        have h1 : (r : ℝ) ^ 2 / (S : ℝ) ^ 2 ≤ (n : ℝ) / (S : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have : ((r * r : Int) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hok.2
          push_cast at this; linarith
        exact h1.trans hmin
      have hdiv_nn : 0 ≤ (r : ℝ) / (S : ℝ) := div_nonneg hrnn (le_of_lt hS)
      nlinarith [norm_nonneg w]

lemma boxInsideCplus_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (hwn : ‖w‖ ≤ 1) (h : boxInsideCplus x y hx hy = true) : InCplus w := by
  unfold boxInsideCplus at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hS := S_pos_R
  have h1R : (442368 : ℝ) / (S : ℝ) ≤ ((y - hy : Int) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)
  have h2R : (-901120 : ℝ) / (S : ℝ) ≤ ((x - hx : Int) : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hS)
  have h3R : ((x + hx : Int) : ℝ) / (S : ℝ) ≤ (933888 : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h3) (le_of_lt hS)
  have h4R : (((x + hx) - (y - hy) : Int) : ℝ) / (S : ℝ) ≤ (409600 : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h4) (le_of_lt hS)
  have h5R : ((-(x - hx) - (y - hy) : Int) : ℝ) / (S : ℝ) ≤ (311296 : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h5) (le_of_lt hS)
  push_cast at h4R h5R
  refine ⟨hwn, h1R.trans hw.2.2.1, h2R.trans hw.1, hw.2.1.trans h3R, ?_, ?_⟩
  · have : ((x + hx : Int) : ℝ) / (S : ℝ) - ((y - hy : Int) : ℝ) / (S : ℝ) ≤ (409600 : ℝ) / (S : ℝ) := by
      push_cast; linarith [sub_div ((x : ℝ) + (hx : ℝ)) ((y : ℝ) - (hy : ℝ)) (S : ℝ)]
    linarith [hw.2.1, hw.2.2.1]
  · have hsp : -(((x - hx : Int) : ℝ) / (S : ℝ)) - ((y - hy : Int) : ℝ) / (S : ℝ) =
        (-((x : ℝ) - (hx : ℝ)) - ((y : ℝ) - (hy : ℝ))) / (S : ℝ) := by push_cast; ring
    linarith [hw.1, hw.2.2.1, h5R]

lemma boxOutsideCplus_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (h : boxOutsideCplus x y hx hy = true) : ¬ InCplus w := by
  intro hc
  unfold boxOutsideCplus at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hS := S_pos_R
  rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · have : ((y + hy : Int) : ℝ) / (S : ℝ) < (442368 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h1) hS
    linarith [hw.2.2.2, hc.2.1]
  · have : ((x + hx : Int) : ℝ) / (S : ℝ) < (-901120 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h2) hS
    linarith [hw.2.1, hc.2.2.1]
  · have : (933888 : ℝ) / (S : ℝ) < ((x - hx : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h3) hS
    linarith [hw.1, hc.2.2.2.1]
  · have : (409600 : ℝ) / (S : ℝ) < (((x - hx) - (y + hy) : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h4) hS
    have hsplit : (((x - hx) - (y + hy) : Int) : ℝ) / (S : ℝ) =
        ((x - hx : Int) : ℝ) / (S : ℝ) - ((y + hy : Int) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith [hw.1, hw.2.2.2, hc.2.2.2.2.1]
  · have : (311296 : ℝ) / (S : ℝ) < ((-(x + hx) - (y + hy) : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast h5) hS
    have hsplit : ((-(x + hx) - (y + hy) : Int) : ℝ) / (S : ℝ) =
        -(((x + hx : Int) : ℝ) / (S : ℝ)) - ((y + hy : Int) : ℝ) / (S : ℝ) := by push_cast; ring
    linarith [hw.2.1, hw.2.2.2, hc.2.2.2.2.2]
  · have hmin := boxRminSq_le hw
    have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos hS)]
      have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr h6
      push_cast at this; linarith
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [hc.1, norm_nonneg w]
    linarith

lemma boxOutsideCminus_sound {x y hx hy : Int} {w : ℂ} (hw : InBox x y hx hy w)
    (h : boxOutsideCminus x y hx hy = true) : ¬ InCminus w := by
  have hwc : InBox x (-y) hx hy (starRingEnd ℂ w) := by
    simp only [InBox, Complex.conj_re, Complex.conj_im]
    refine ⟨hw.1, hw.2.1, ?_, ?_⟩
    · have : ((-y - hy : Int) : ℝ) / (S : ℝ) = -(((y + hy : Int) : ℝ) / (S : ℝ)) := by push_cast; ring
      rw [this]; linarith [hw.2.2.2]
    · have : ((-y + hy : Int) : ℝ) / (S : ℝ) = -(((y - hy : Int) : ℝ) / (S : ℝ)) := by push_cast; ring
      rw [this]; linarith [hw.2.2.1]
  exact boxOutsideCplus_sound hwc h

-- Fixed-point rounding lemmas!
private lemma ediv_S_err (a : Int) : |((a / S : Int) : ℝ) - (a : ℝ) / (S : ℝ)| ≤ 1 := by
  have hS := S_pos_R
  have hSI := S_pos_Int
  have hmod_nn := Int.emod_nonneg a (ne_of_gt hSI)
  have hmod_lt := Int.emod_lt_of_pos a hSI
  have hdiv := Int.mul_ediv_add_emod a S
  have h1 : ((S * (a / S) : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr (by omega)
  have h2 : (a : ℝ) < ((S * (a / S) + S : Int) : ℝ) := Int.cast_lt.mpr (by omega)
  push_cast at h1 h2
  have hle1 : ((a / S : Int) : ℝ) ≤ (a : ℝ) / (S : ℝ) := (le_div_iff₀ hS).mpr (by linarith)
  have hlt2 : (a : ℝ) / (S : ℝ) < ((a / S : Int) : ℝ) + 1 := by
    rw [div_lt_iff₀ hS]; linarith
  rw [abs_le]
  constructor <;> linarith

lemma fpMul_err (x y : GInt) :
    ‖(fpMul x y).toScaled - x.toScaled * y.toScaled‖ ≤ (2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  set d1 : ℝ := (((x.re * y.re - x.im * y.im) / S : Int) : ℝ) - ((x.re * y.re - x.im * y.im : Int) : ℝ) / (S : ℝ)
  set d2 : ℝ := (((x.re * y.im + x.im * y.re) / S : Int) : ℝ) - ((x.re * y.im + x.im * y.re : Int) : ℝ) / (S : ℝ)
  have hre : ((fpMul x y).toScaled - x.toScaled * y.toScaled).re = d1 / (S : ℝ) := by
    rw [Complex.sub_re, Complex.mul_re, GInt.toScaled_re, GInt.toScaled_re, GInt.toScaled_re,
      GInt.toScaled_im, GInt.toScaled_im]
    dsimp only [fpMul, d1]; push_cast; field_simp [ne_of_gt hS]
  have him : ((fpMul x y).toScaled - x.toScaled * y.toScaled).im = d2 / (S : ℝ) := by
    rw [Complex.sub_im, Complex.mul_im, GInt.toScaled_im, GInt.toScaled_re, GInt.toScaled_re,
      GInt.toScaled_im, GInt.toScaled_im]
    dsimp only [fpMul, d2]; push_cast; field_simp [ne_of_gt hS]
  have e1 : |d1| ≤ 1 := ediv_S_err (x.re * y.re - x.im * y.im)
  have e2 : |d2| ≤ 1 := ediv_S_err (x.re * y.im + x.im * y.re)
  have hsq : ‖(fpMul x y).toScaled - x.toScaled * y.toScaled‖ ^ 2 ≤ ((2 : ℝ) / (S : ℝ)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have ha : d1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp e1]
    have hb : d2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp e2]
    have hdiv : (d1 / (S : ℝ)) * (d1 / (S : ℝ)) + (d2 / (S : ℝ)) * (d2 / (S : ℝ)) =
        (d1 ^ 2 + d2 ^ 2) / (S : ℝ) ^ 2 := by ring
    rw [hdiv, div_pow]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith [norm_nonneg ((fpMul x y).toScaled - x.toScaled * y.toScaled), div_nonneg (show (0:ℝ) ≤ 2 by norm_num) (le_of_lt hS)]

lemma fpScaleReal_err (x : GInt) (r : Int) :
    ‖(⟨(x.re * r) / S, (x.im * r) / S⟩ : GInt).toScaled - x.toScaled * ((r : ℝ) / (S : ℝ))‖ ≤ (2 : ℝ) / (S : ℝ) := by
  have heq : (⟨(x.re * r) / S, (x.im * r) / S⟩ : GInt) = fpMul x ⟨r, 0⟩ := by
    simp [fpMul]
  have hsc : (⟨r, 0⟩ : GInt).toScaled = ((r : ℝ) : ℂ) / ((S : ℝ) : ℂ) := by
    simp [GInt.toScaled, GInt.toComplex]
  rw [heq, ← hsc]
  exact fpMul_err x ⟨r, 0⟩

lemma fpRealPow_err {r : Int} (hr : 0 ≤ r) : ∀ k : Nat,
    0 ≤ ((fpRealPow r k).2 : ℝ) ∧
    |((fpRealPow r k).1 : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ k| ≤ ((fpRealPow r k).2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  have hSI := S_pos_Int
  have hrR : (0 : ℝ) ≤ (r : ℝ) := int_cast_nn hr
  intro k
  induction k with
  | zero =>
    simp only [fpRealPow, pow_zero, Int.cast_zero, zero_div]
    rw [div_self (ne_of_gt hS), sub_self, abs_zero]; exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    cases k with
    | zero =>
      change 0 ≤ ((0 : Int) : ℝ) ∧ |(r : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ 1| ≤ ((0 : Int) : ℝ) / (S : ℝ)
      simp
    | succ k' =>
      change 0 ≤ ((cdiv ((fpRealPow r (k' + 1)).2 * r) S + 1 : Int) : ℝ) ∧
        |((((fpRealPow r (k' + 1)).1 * r) / S : Int) : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ (k' + 2)| ≤
        ((cdiv ((fpRealPow r (k' + 1)).2 * r) S + 1 : Int) : ℝ) / (S : ℝ)
      rcases ih with ⟨herr_nn, ih_err⟩
      have hcdv := cdiv_ge_div (a := (fpRealPow r (k' + 1)).2 * r) hSI
      have hcdv_nn : 0 ≤ (cdiv ((fpRealPow r (k' + 1)).2 * r) S : ℝ) := by
        have : 0 ≤ (((fpRealPow r (k' + 1)).2 * r : Int) : ℝ) / (S : ℝ) := by push_cast; positivity
        linarith
      refine ⟨by push_cast; linarith, ?_⟩
      set cur := (fpRealPow r (k' + 1)).1
      set err := (fpRealPow r (k' + 1)).2
      have hround : |(((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ))| ≤ 1 / (S : ℝ) := by
        have he := ediv_S_err (cur * r)
        have hrew : (((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) =
            ((((cur * r) / S : Int) : ℝ) - ((cur * r : Int) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        rw [hrew, abs_div, abs_of_pos hS]
        exact div_le_div_of_nonneg_right he (le_of_lt hS)
      have hprop : |((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (k' + 2)| ≤
          ((err : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by
        have : ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (k' + 2) =
            (((cur : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (k' + 1)) * ((r : ℝ) / (S : ℝ)) := by ring
        rw [this, abs_mul, abs_of_nonneg (div_nonneg hrR (le_of_lt hS))]
        calc _ ≤ ((err : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) :=
              mul_le_mul_of_nonneg_right ih_err (div_nonneg hrR (le_of_lt hS))
          _ = ((err : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      have htri : |(((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((r : ℝ) / (S : ℝ)) ^ (k' + 2)| ≤
          |(((cur * r) / S : Int) : ℝ) / (S : ℝ) - ((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ))| +
          |((cur : ℝ) / (S : ℝ)) * ((r : ℝ) / (S : ℝ)) - ((r : ℝ) / (S : ℝ)) ^ (k' + 2)| :=
        abs_sub_le _ _ _
      have hfin : ((err : ℝ) * (r : ℝ) / (S : ℝ)) / (S : ℝ) + 1 / (S : ℝ) ≤
          ((cdiv (err * r) S + 1 : Int) : ℝ) / (S : ℝ) := by
        push_cast at hcdv ⊢
        rw [add_div]
        linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
      linarith

lemma fpPowChecked_err (x : GInt) : ∀ k : Nat, (fpPowChecked x k).1 = true →
    0 ≤ ((fpPowChecked x k).2.2 : ℝ) ∧
    ‖(fpPowChecked x k).2.1.toScaled - x.toScaled ^ k‖ ≤ ((fpPowChecked x k).2.2 : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  have hSI := S_pos_Int
  intro k
  induction k with
  | zero =>
    intro _
    simp only [fpPowChecked, pow_zero, Int.cast_zero, zero_div]
    have : (⟨S, 0⟩ : GInt).toScaled = 1 := by
      simp [GInt.toScaled, GInt.toComplex, div_self S_ne_C]
    rw [this, sub_self, norm_zero]; exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro _
      change 0 ≤ ((0 : Int) : ℝ) ∧ ‖x.toScaled - x.toScaled ^ 1‖ ≤ ((0 : Int) : ℝ) / (S : ℝ)
      simp
    | succ k' =>
      intro hok
      change ((normUpperChecked x).1 && (fpPowChecked x (k' + 1)).1) = true at hok
      rw [Bool.and_eq_true] at hok
      have hx_ub := normUpperChecked_sound hok.1 rfl
      rcases ih hok.2 with ⟨herr_nn, ih_err⟩
      set cur := (fpPowChecked x (k' + 1)).2.1
      set err := (fpPowChecked x (k' + 1)).2.2
      set xUb := (normUpperChecked x).2
      have hcdv := cdiv_ge_div (a := err * xUb) hSI
      have hcdv_nn : 0 ≤ (cdiv (err * xUb) S : ℝ) := by
        have : 0 ≤ ((err * xUb : Int) : ℝ) / (S : ℝ) := by push_cast; have := hx_ub.2; positivity
        linarith
      refine ⟨by change 0 ≤ ((cdiv (err * xUb) S + 2 : Int) : ℝ); push_cast; linarith, ?_⟩
      change ‖(fpMul cur x).toScaled - x.toScaled ^ (k' + 2)‖ ≤ ((cdiv (err * xUb) S + 2 : Int) : ℝ) / (S : ℝ)
      have hsplit : (fpMul cur x).toScaled - x.toScaled ^ (k' + 2) =
          ((fpMul cur x).toScaled - cur.toScaled * x.toScaled) +
          (cur.toScaled - x.toScaled ^ (k' + 1)) * x.toScaled := by ring
      rw [hsplit]
      have h1 := fpMul_err cur x
      have hx_sc : ‖x.toScaled‖ ≤ (xUb : ℝ) / (S : ℝ) := by
        unfold GInt.toScaled
        rw [norm_div]
        have hSn : ‖(S : ℂ)‖ = (S : ℝ) := by
          have : (S : ℂ) = ((S : ℝ) : ℂ) := by norm_cast
          rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS)]
        rw [hSn]; exact div_le_div_of_nonneg_right hx_ub.1 (le_of_lt hS)
      have h2 : ‖(cur.toScaled - x.toScaled ^ (k' + 1)) * x.toScaled‖ ≤
          ((err : ℝ) * (xUb : ℝ) / (S : ℝ)) / (S : ℝ) := by
        rw [norm_mul]
        calc _ ≤ ((err : ℝ) / (S : ℝ)) * ((xUb : ℝ) / (S : ℝ)) :=
              mul_le_mul ih_err hx_sc (norm_nonneg _) (div_nonneg herr_nn (le_of_lt hS))
          _ = ((err : ℝ) * (xUb : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      have htri := norm_add_le ((fpMul cur x).toScaled - cur.toScaled * x.toScaled)
        ((cur.toScaled - x.toScaled ^ (k' + 1)) * x.toScaled)
      have hfin : (2 : ℝ) / (S : ℝ) + ((err : ℝ) * (xUb : ℝ) / (S : ℝ)) / (S : ℝ) ≤
          ((cdiv (err * xUb) S + 2 : Int) : ℝ) / (S : ℝ) := by
        push_cast at hcdv ⊢
        rw [add_div]
        linarith [div_le_div_of_nonneg_right hcdv (le_of_lt hS)]
      linarith

lemma approxInvChecked_sound {c : GInt} (hok : (approxInvChecked c).1 = true) :
    let z0 := (approxInvChecked c).2.1
    let eta := (approxInvChecked c).2.2
    0 ≤ (eta : ℝ) ∧ ‖(1 : ℂ) - c.toScaled * z0.toScaled‖ ≤ (eta : ℝ) / (S : ℝ) := by
  have hS := S_pos_R
  have hSI := S_pos_Int
  unfold approxInvChecked at hok ⊢
  dsimp only at hok ⊢
  by_cases hnsq : c.normSq ≤ 0
  · rw [if_pos hnsq] at hok; simp at hok
  · rw [if_neg hnsq] at hok ⊢
    set z0 : GInt := ⟨(c.re * S * S) / c.normSq, (-c.im * S * S) / c.normSq⟩
    set prod := GInt.mul c z0
    have hn := normUpperChecked_sound hok rfl
    have hcdv := cdiv_ge_div (a := (normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2) hSI
    have hcdv_nn : 0 ≤ (cdiv (normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2 S : ℝ) := by
      have : 0 ≤ ((normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2 : ℝ) / (S : ℝ) := div_nonneg hn.2 (le_of_lt hS)
      linarith
    refine ⟨hcdv_nn, ?_⟩
    have hident : (1 : ℂ) - c.toScaled * z0.toScaled =
        (⟨S * S - prod.re, -prod.im⟩ : GInt).toComplex / ((S : ℂ) * (S : ℂ)) := by
      have hmul : c.toComplex * z0.toComplex = prod.toComplex := (GInt.toComplex_mul c z0).symm
      unfold GInt.toScaled
      rw [div_mul_div_comm, hmul]
      have hSC := S_ne_C
      rw [one_sub_div (mul_ne_zero hSC hSC)]
      congr 1
      apply Complex.ext <;> simp [GInt.toComplex]
    rw [hident, norm_div, norm_mul]
    have hSn : ‖(S : ℂ)‖ = (S : ℝ) := by
      have : (S : ℂ) = ((S : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS)]
    rw [hSn]
    calc ‖(⟨S * S - prod.re, -prod.im⟩ : GInt).toComplex‖ / ((S : ℝ) * (S : ℝ))
        ≤ ((normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2 : ℝ) / ((S : ℝ) * (S : ℝ)) :=
          div_le_div_of_nonneg_right hn.1 (by positivity)
      _ = (((normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2 : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      _ ≤ (cdiv (normUpperChecked ⟨S * S - prod.re, -prod.im⟩).2 S : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right hcdv (le_of_lt hS)

-- ============================================================================
-- PART 2: STAGE 0, STAGE 1b, DOUBLE-CRIT, AND STAGE 1c SOUNDNESS
-- ============================================================================

/-- Exact algebraic identity: `polyEvalC (h8CenterList x y) u + polyEvalC h8BList u * dw = H8Poly (c + dw) u`. -/
lemma h8_polyEvalC_eq (x y : Int) (dw u : ℂ) :
    polyEvalC (h8CenterList x y) u + polyEvalC h8BList u * dw =
      H8Poly ((⟨x, y⟩ : GInt).toScaled + dw) u := by
  unfold h8CenterList h8BList H8Poly
  rw [polyEvalC_len6, polyEvalC_len6]
  simp only [GInt.toScaled, GInt.toComplex]
  push_cast
  have hSC := S_ne_C
  field_simp [hSC]
  ring

/-- **Stage 0 Full Ball Theorem (`‖a - 1‖ ≤ 1/20, Im(a) ≥ 0, ‖a‖ ≤ 1, ‖v‖ ≤ 1, (a,v) ≠ (1,1)`)**:
    Combines analytic `stage0_H8_wide_ball` (`‖v - 1‖ ≤ 1/4`) with the 1-leaf `checkStage0Box`
    and 1-leaf `checkStage0A1` outer-circle certificates via homotopy + Minimum Modulus! -/
theorem stage0_full_ball_sound
    (hBox : checkStage0Box = true) (hA1 : checkStage0A1 = true)
    {a v : ℂ} (ha : ‖a‖ ≤ 1) (ha_ball : ‖a - 1‖ ≤ 1 / 20) (ha_im : 0 ≤ a.im)
    (hv : ‖v‖ ≤ 1) (hne : a ≠ 1 ∨ v ≠ 1) :
    105 < ‖H8Poly a v‖ := by
  have hH8_eq : ∀ a' v' : ℂ,
      H8Poly a' v' = (105 : ℂ) * ((8 : ℂ) * P1Form 8 (fun i : Fin 6 => if i = Fin.last 5 then a' else v')) := by
    intro a' v'
    have h105 := exact_H8_integer_identity a' v'
    unfold H8Poly; linear_combination -h105
  have hwide : ∀ a' v' : ℂ, ‖a'‖ ≤ 1 → ‖v'‖ ≤ 1 → (a' ≠ 1 ∨ v' ≠ 1) →
      ‖a' - 1‖ ≤ 1 / 20 → ‖v' - 1‖ ≤ 1 / 4 → 105 < ‖H8Poly a' v'‖ := by
    intro a' v' ha' hv' hne' hab' hvb'
    rw [hH8_eq, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]
    have := stage0_H8_wide_ball ha' hv' hne' hab' hvb'
    linarith
  have hH8_diff : ∀ a' : ℂ, Differentiable ℂ (fun z => H8Poly a' z) := by
    intro a'; unfold H8Poly; fun_prop
  by_cases ha1 : a = 1
  · subst ha1
    have hv_ne : v ≠ 1 := hne.resolve_left (fun h => h rfl)
    by_cases hvb : ‖v - 1‖ ≤ 1 / 4
    · exact hwide 1 v (by simp) hv (Or.inr hv_ne) (by norm_num) hvb
    · -- `a = 1`, `‖v‖ ≤ 1`, `‖v - 1‖ > 1/4`: `H8Poly 1` is zero-free on `‖z‖ ≤ 1` (`schurCohn5_sound`)
      -- and `105 ≤ ‖H8Poly 1 z‖` on `‖z‖ = 1` (with strict `105 < ‖H8Poly 1 z‖` for `z ≠ 1`).
      -- For `‖v‖ = 1`: immediate from `checkStage0A1`! For `‖v‖ < 1`: Strict Maximum Modulus on `1 / H8Poly 1`!
      unfold checkStage0A1 at hA1
      have hbdy_a1 : ∀ u : ℂ, ‖u‖ = 1 → (1 / 4 : ℝ) < ‖u - 1‖ → 105 < ‖H8Poly 1 u‖ := by
        intro u hu hgt
        have hF : ∀ z : ℂ, H8Poly 1 z = polyEvalC (h8CenterList S 0) z + polyEvalC [] z * 0 + polyEvalC [] z * 0 := by
          intro z
          have h1 := h8_polyEvalC_eq S 0 0 z
          have hS1 : (⟨S, 0⟩ : GInt).toScaled = 1 := by simp [GInt.toScaled, GInt.toComplex, div_self S_ne_C]
          simp only [polyEvalC, mul_zero, zero_mul, add_zero, hS1] at h1 ⊢
          exact h1.symm
        have hbd := checkPolyCircle_bdy_sound validGrid2 hA1 0 0
          (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (by simp) (by simp)
          (fun z => H8Poly 1 z) (fun z _ _ => by rw [hF z, sub_self, norm_zero]; simp)
          u hu (fun _ => hgt) 1 (Set.right_mem_Icc.mpr zero_le_one)
        simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at hbd
        have hlt : (105 : ℝ) < ((105 * S + 1 : Int) : ℝ) / (S : ℝ) := by
          have hS := S_pos_R; rw [lt_div_iff₀ hS]; push_cast; linarith
        exact lt_of_lt_of_le hlt hbd
      rcases eq_or_lt_of_le hv with hv_eq | hv_lt
      · exact hbdy_a1 v hv_eq (lt_of_not_ge hvb)
      · -- `‖v‖ < 1`: zero-freeness of `H8Poly 1` on `‖z‖ ≤ 1` from `schurCohnList`!
        have hsc : schurCohnList (h8CenterList S 0) = true := by
          unfold checkPolyCircle at hA1
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hA1
          exact hA1.1.1.1.1.2
        have hno0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H8Poly 1 z ≠ 0 := by
          intro z hz
          have h1 := h8_polyEvalC_eq S 0 0 z
          have hS1 : (⟨S, 0⟩ : GInt).toScaled = 1 := by simp [GInt.toScaled, GInt.toComplex, div_self S_ne_C]
          simp only [mul_zero, add_zero, hS1] at h1
          rw [← h1]; exact schurCohnList_sound hsc z hz
        have hbdy_ge : ∀ z : ℂ, ‖z‖ = 1 → (105 : ℝ) ≤ ‖H8Poly 1 z‖ := by
          intro z hz
          by_cases hz1 : z = 1
          · subst hz1; norm_num [H8Poly]
          · by_cases hzb : ‖z - 1‖ ≤ 1 / 4
            · exact le_of_lt (hwide 1 z (by simp) (le_of_eq hz) (Or.inr hz1) (by norm_num) hzb)
            · exact le_of_lt (hbdy_a1 z hz (lt_of_not_ge hzb))
        have hge := min_modulus_closedBall zero_lt_one (by norm_num : (0 : ℝ) < 105)
          (hH8_diff 1) hno0 hbdy_ge v hv
        -- Strict `105 < ‖H8Poly 1 v‖` since `‖H8Poly 1 0‖ = 280 ≠ 105` (Maximum Modulus Principle)!
        rcases eq_or_lt_of_le hge with heq | hlt
        · exfalso
          have hdiff_inv : DiffContOnCl ℂ (fun z => (H8Poly 1 z)⁻¹) (ball (0 : ℂ) 1) := by
            refine ⟨fun z hz => ((hH8_diff 1).differentiableAt.inv (hno0 z (le_of_lt (mem_ball_zero_iff.mp hz)))).differentiableWithinAt,
              fun z hz => by
                rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at hz
                exact ((hH8_diff 1).continuous.continuousAt.inv₀ (hno0 z hz)).continuousWithinAt⟩
          have hmax : IsMaxOn (norm ∘ fun z => (H8Poly 1 z)⁻¹) (ball (0 : ℂ) 1) v := by
            intro z hz
            simp only [Function.comp_apply, norm_inv]
            rw [← heq]
            have hz_ge := min_modulus_closedBall zero_lt_one (by norm_num : (0 : ℝ) < 105)
              (hH8_diff 1) hno0 hbdy_ge z (le_of_lt (mem_ball_zero_iff.mp hz))
            exact inv_anti₀ (by norm_num) hz_ge
          have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
            (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hdiff_inv.differentiableOn
            (mem_ball_zero_iff.mpr hv_lt) hmax
          have h0_eq : (H8Poly 1 0)⁻¹ = (H8Poly 1 v)⁻¹ := hconst (mem_ball_zero_iff.mpr (by simp))
          have h0_norm : ‖(H8Poly 1 0)⁻¹‖ = ‖(H8Poly 1 v)⁻¹‖ := congrArg norm h0_eq
          rw [norm_inv, norm_inv, ← heq] at h0_norm
          have h280 : ‖H8Poly 1 0‖ = 280 := by norm_num [H8Poly]
          rw [h280] at h0_norm
          norm_num at h0_norm
        · exact hlt
  · -- `a ≠ 1`: Homotopy `a_t = (1 - t) a_0 + t a` from `a_0 = (31/32, 1/32)`!
    set x0 : Int := 1015808
    set y0 : Int := 32768
    set a0 : ℂ := (⟨x0, y0⟩ : GInt).toScaled
    have hS_val : (S : ℝ) = 1048576 := by unfold S; norm_num
    have ha0_re : a0.re = 31 / 32 := by rw [GInt.toScaled_re]; dsimp [x0]; rw [hS_val]; norm_num
    have ha0_im : a0.im = 1 / 32 := by rw [GInt.toScaled_im]; dsimp [y0]; rw [hS_val]; norm_num
    have ha0_norm : ‖a0‖ ≤ 1 := by
      have hsq : ‖a0‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ha0_re, ha0_im]; norm_num
      nlinarith [norm_nonneg a0]
    have ha0_ball : ‖a0 - 1‖ ≤ 1 / 20 := by
      have hsq : ‖a0 - 1‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, ha0_re, ha0_im]; norm_num
      nlinarith [norm_nonneg (a0 - 1)]
    have ha_inbox : InBox x0 y0 32768 32768 a := by
      have hre_le : a.re ≤ 1 := (abs_le.mp ((Complex.abs_re_le_norm a).trans ha)).2
      have hre_ge : 19 / 20 ≤ a.re := by
        have := (abs_le.mp ((Complex.abs_re_le_norm (a - 1)).trans ha_ball)).1
        simp only [Complex.sub_re, Complex.one_re] at this; linarith
      have him_le : a.im ≤ 1 / 20 := by
        have := (abs_le.mp ((Complex.abs_im_le_norm (a - 1)).trans ha_ball)).2
        simp only [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
      unfold InBox; rw [hS_val]; push_cast; dsimp only [x0, y0]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    unfold checkStage0Box at hBox
    rw [Bool.and_eq_true] at hBox
    rcases hBox with ⟨hokR, hchk⟩
    have hdw := inBox_dw_bounds ha_inbox (by omega) (by omega) hokR
    have hsc : schurCohnList (h8CenterList x0 y0) = true := by
      unfold checkPolyCircle at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      exact hchk.1.1.1.1.2
    let H : ℝ → ℂ → ℂ := fun t z => ((1 - t : ℝ) : ℂ) * polyEvalC (h8CenterList x0 y0) z + ((t : ℝ) : ℂ) * H8Poly a z
    have hH_eq : ∀ t z, H t z = H8Poly (((1 - t : ℝ) : ℂ) * a0 + ((t : ℝ) : ℂ) * a) z := by
      intro t z
      have h0 : polyEvalC (h8CenterList x0 y0) z = H8Poly a0 z := by
        have h1 := h8_polyEvalC_eq x0 y0 0 z
        simp only [mul_zero, add_zero] at h1
        exact h1
      dsimp only [H]; rw [h0]; unfold H8Poly; push_cast; ring
    have hH_cont : Continuous (Function.uncurry H) := by
      dsimp only [Function.uncurry, H]
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
        ((polyEvalC_differentiable _).continuous.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul ((hH8_diff a).continuous.comp continuous_snd))
    have hH_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (H t) := fun t _ =>
      ((differentiable_const _).mul (polyEvalC_differentiable _)).add ((differentiable_const _).mul (hH8_diff a))
    have hH_0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H 0 z ≠ 0 := by
      intro z hz
      simp only [H, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
      exact schurCohnList_sound hsc z hz
    have hH_bdy_strict : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → 105 < ‖H t z‖ := by
      intro t ht z hz
      by_cases hzb : ‖z - 1‖ ≤ 1 / 4
      · rw [hH_eq]
        set at_ : ℂ := ((1 - t : ℝ) : ℂ) * a0 + ((t : ℝ) : ℂ) * a
        have hat_n : ‖at_‖ ≤ 1 := by
          calc ‖at_‖ ≤ ‖((1 - t : ℝ) : ℂ) * a0‖ + ‖((t : ℝ) : ℂ) * a‖ := norm_add_le _ _
            _ = (1 - t) * ‖a0‖ + t * ‖a‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
            _ ≤ (1 - t) * 1 + t * 1 := by nlinarith [ht.1, ht.2, ha0_norm, ha]
            _ = 1 := by ring
        have hat_b : ‖at_ - 1‖ ≤ 1 / 20 := by
          have hsub : at_ - 1 = ((1 - t : ℝ) : ℂ) * (a0 - 1) + ((t : ℝ) : ℂ) * (a - 1) := by
            dsimp only [at_]; push_cast; ring
          rw [hsub]
          calc _ ≤ ‖((1 - t : ℝ) : ℂ) * (a0 - 1)‖ + ‖((t : ℝ) : ℂ) * (a - 1)‖ := norm_add_le _ _
            _ = (1 - t) * ‖a0 - 1‖ + t * ‖a - 1‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
            _ ≤ (1 - t) * (1 / 20) + t * (1 / 20) := by nlinarith [ht.1, ht.2, ha0_ball, ha_ball]
            _ = 1 / 20 := by ring
        have hat_ne : at_ ≠ 1 := by
          by_cases ht1 : t = 1
          · subst ht1; simpa [at_] using ha1
          · intro h1
            have him : at_.im = (1 - t) * (1 / 32) + t * a.im := by
              simp [at_, Complex.add_im, Complex.mul_im, ha0_im]
            have h1im : at_.im = 0 := by rw [h1]; simp
            have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
            nlinarith [ht.1, ha_im]
        exact hwide at_ z hat_n (le_of_eq hz) (Or.inl hat_ne) hat_b hzb
      · have hbd := checkPolyCircle_bdy_sound validGrid3 hchk (a - a0) 0
          (fun _ => hdw.1) (fun _ => hdw.2.1) hdw.2.2 (by simp) (by simp) (by simp)
          (fun w => H8Poly a w)
          (fun w _ _ => by
            have h1 := h8_polyEvalC_eq x0 y0 (a - a0) w
            simp only [a0, add_sub_cancel, polyEvalC, zero_mul, add_zero] at h1 ⊢
            rw [h1, sub_self, norm_zero]; simp)
          z hz (fun _ => lt_of_not_ge hzb) t ht
        have hlt : (105 : ℝ) < ((105 * S + 1 : Int) : ℝ) / (S : ℝ) := by
          have hS := S_pos_R; rw [lt_div_iff₀ hS]; push_cast; linarith
        exact lt_of_lt_of_le hlt hbd
    have hhom := zero_free_and_lower_bound_of_homotopy zero_lt_one (by norm_num : (0 : ℝ) < 105)
      hH_cont hH_diff hH_0 (fun t ht z hz => le_of_lt (hH_bdy_strict t ht z hz))
      1 (Set.right_mem_Icc.mpr zero_le_one)
    have hno0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H8Poly a z ≠ 0 := by
      intro z hz h0
      have h1 := hhom z hz
      simp only [H, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul, h0, norm_zero] at h1
      linarith
    -- Compactness on `sphere 0 1` lifts pointwise strict `105 < ‖H8Poly a z‖` to a uniform `m' > 105`!
    have hcomp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    have hne_sp : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
    rcases hcomp.exists_isMinOn hne_sp (hH8_diff a).continuous.norm.continuousOn with ⟨zmin, hzmin, hmin⟩
    have hzmin_n : ‖zmin‖ = 1 := mem_sphere_zero_iff_norm.mp hzmin
    have hm_gt : 105 < ‖H8Poly a zmin‖ := by
      have := hH_bdy_strict 1 (Set.right_mem_Icc.mpr zero_le_one) zmin hzmin_n
      simpa only [H, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] using this
    have hge := min_modulus_closedBall zero_lt_one (by linarith) (hH8_diff a) hno0
      (fun z hz => hmin (mem_sphere_zero_iff_norm.mpr hz)) v hv
    linarith

/-- **Stage 1b Soundness (`‖w_k‖ ≤ 183 / 200`)**:
    Certifies `105 < ‖105 * 8 * G_8((183/200) u)‖` for all `‖u‖ ≤ 1` from `checkStage1b = true`! -/
theorem stage1b_sound (h1b : checkStage1b = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      105 < ‖(420 : ℂ) - 840 * ((183 / 200 : ℂ) * u) + 1050 * ((183 / 200 : ℂ) * u) ^ 2 -
        840 * ((183 / 200 : ℂ) * u) ^ 3 + 420 * ((183 / 200 : ℂ) * u) ^ 4 -
        120 * ((183 / 200 : ℂ) * u) ^ 5 + 15 * ((183 / 200 : ℂ) * u) ^ 6‖ := by
  let F : ℂ → ℂ := fun u =>
    420 - 840 * ((183 / 200 : ℂ) * u) + 1050 * ((183 / 200 : ℂ) * u) ^ 2 -
    840 * ((183 / 200 : ℂ) * u) ^ 3 + 420 * ((183 / 200 : ℂ) * u) ^ 4 -
    120 * ((183 / 200 : ℂ) * u) ^ 5 + 15 * ((183 / 200 : ℂ) * u) ^ 6
  have hF_diff : Differentiable ℂ F := by dsimp only [F]; fun_prop
  have hF_approx : ∀ u : ℂ, ‖u‖ = 1 →
      ‖F u - (polyEvalC stage1bList u + polyEvalC [] u * 0 + polyEvalC [] u * 0)‖ ≤ (7 : ℝ) / (S : ℝ) := by
    intro u hu
    simp only [polyEvalC, zero_mul, add_zero]
    unfold stage1bList F
    rw [polyEvalC_len7]
    simp only [GInt.toScaled, GInt.toComplex, Int.cast_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have hS : (S : ℂ) = 1048576 := by unfold S; norm_num
    have hSR : (S : ℝ) = 1048576 := by unfold S; norm_num
    rw [hS, hSR]
    -- Exact coefficient difference polynomial `∑ d_k u^k` where `∑ |d_k| < 7 / S`!
    set d1 : ℂ := (-840 * (183 / 200 : ℂ) - (-805935514 : ℂ) / 1048576)
    set d2 : ℂ := (1050 * (183 / 200 : ℂ) ^ 2 - (921788744 : ℂ) / 1048576)
    set d3 : ℂ := (-840 * (183 / 200 : ℂ) ^ 3 - (-674749360 : ℂ) / 1048576)
    set d4 : ℂ := (420 * (183 / 200 : ℂ) ^ 4 - (308697832 : ℂ) / 1048576)
    set d5 : ℂ := (-120 * (183 / 200 : ℂ) ^ 5 - (-80702433 : ℂ) / 1048576)
    set d6 : ℂ := (15 * (183 / 200 : ℂ) ^ 6 - (9230341 : ℂ) / 1048576)
    have hrew : (420 : ℂ) - 840 * ((183 / 200 : ℂ) * u) + 1050 * ((183 / 200 : ℂ) * u) ^ 2 -
        840 * ((183 / 200 : ℂ) * u) ^ 3 + 420 * ((183 / 200 : ℂ) * u) ^ 4 -
        120 * ((183 / 200 : ℂ) * u) ^ 5 + 15 * ((183 / 200 : ℂ) * u) ^ 6 -
        ((440401920 : ℂ) / 1048576 + (-805935514 : ℂ) / 1048576 * u +
         (921788744 : ℂ) / 1048576 * u ^ 2 + (-674749360 : ℂ) / 1048576 * u ^ 3 +
         (308697832 : ℂ) / 1048576 * u ^ 4 + (-80702433 : ℂ) / 1048576 * u ^ 5 +
         (9230341 : ℂ) / 1048576 * u ^ 6) =
        d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 + d6 * u ^ 6 := by
      dsimp only [d1, d2, d3, d4, d5, d6]; ring
    push_cast
    rw [hrew]
    have htri : ‖d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 + d6 * u ^ 6‖ ≤
        ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ := by
      have t1 := norm_add_le (d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5) (d6 * u ^ 6)
      have t2 := norm_add_le (d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4) (d5 * u ^ 5)
      have t3 := norm_add_le (d1 * u + d2 * u ^ 2 + d3 * u ^ 3) (d4 * u ^ 4)
      have t4 := norm_add_le (d1 * u + d2 * u ^ 2) (d3 * u ^ 3)
      have t5 := norm_add_le (d1 * u) (d2 * u ^ 2)
      simp only [norm_mul, norm_pow, hu, one_pow, mul_one] at t1 t2 t3 t4 t5
      linarith
    have hb1 : ‖d1‖ ≤ 1 / 1048576 := by
      have : d1 = (((-840 * (183 / 200 : ℝ) - (-805935514 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d1]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hb2 : ‖d2‖ ≤ 1 / 1048576 := by
      have : d2 = (((1050 * (183 / 200 : ℝ) ^ 2 - (921788744 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d2]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hb3 : ‖d3‖ ≤ 1 / 1048576 := by
      have : d3 = (((-840 * (183 / 200 : ℝ) ^ 3 - (-674749360 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d3]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hb4 : ‖d4‖ ≤ 1 / 1048576 := by
      have : d4 = (((420 * (183 / 200 : ℝ) ^ 4 - (308697832 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d4]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hb5 : ‖d5‖ ≤ 1 / 1048576 := by
      have : d5 = (((-120 * (183 / 200 : ℝ) ^ 5 - (-80702433 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d5]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    have hb6 : ‖d6‖ ≤ 1 / 1048576 := by
      have : d6 = (((15 * (183 / 200 : ℝ) ^ 6 - (9230341 : ℝ) / 1048576) : ℝ) : ℂ) := by dsimp [d6]; push_cast; ring
      rw [this, Complex.norm_real]; norm_num
    calc ‖d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4 + d5 * u ^ 5 + d6 * u ^ 6‖
        ≤ ‖d1‖ + ‖d2‖ + ‖d3‖ + ‖d4‖ + ‖d5‖ + ‖d6‖ := htri
      _ ≤ 1 / 1048576 + 1 / 1048576 + 1 / 1048576 + 1 / 1048576 + 1 / 1048576 + 1 / 1048576 :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5) hb6
      _ ≤ 7 / 1048576 := by norm_num
  have hres := checkPolyCircle_sound validGrid3 h1b 0 0
    (fun _ => by simp) (fun _ => by simp) (by simp) (by simp) (by simp) (by simp) F hF_diff hF_approx
  intro u hu
  have hgt := hres u hu
  have htarget : ((105 * S : Int) : ℝ) / (S : ℝ) = 105 := by
    push_cast; field_simp [ne_of_gt S_pos_R]
  rw [htarget] at hgt
  exact hgt

/-- **Double-crit Soundness (`w_1 = w_2 = 1`, `w_3` in box `(x, y, hx, hy)`)**:
    Certifies `105 < ‖Q1 1 w2 v‖` for all `w2 ∈ Box` and all `‖v‖ ≤ 1`. -/
theorem checkDoubleCritTree_sound (t : Box2DTree) :
    ∀ (x y hx hy : Int), checkDoubleCritTree x y hx hy t = true →
      ∀ (w2 v : ℂ), InBox x y hx hy w2 → ‖v‖ ≤ 1 → 105 < ‖Q1 1 w2 v‖ := by
  induction t with
  | leaf g =>
    intro x y hx hy hchk w2 v hw2 hv
    unfold checkDoubleCritTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hokR, hhx⟩, hhy⟩, hpc⟩
    have hdw := inBox_dw_bounds hw2 hhx hhy hokR
    have hF_diff : Differentiable ℂ (fun u => Q1 1 w2 u) := by unfold Q1 J0 J1 J2; fun_prop
    have hF_eq : ∀ u : ℂ, Q1 1 w2 u = polyEvalC (dcCenterList x y) u +
        polyEvalC dcDerivList u * (w2 - (⟨x, y⟩ : GInt).toScaled) + polyEvalC [] u * 0 := by
      intro u
      unfold Q1 J0 J1 J2 dcCenterList dcDerivList
      rw [polyEvalC_len5, polyEvalC_len5]
      simp only [polyEvalC, zero_mul, add_zero, GInt.toScaled, GInt.toComplex]
      push_cast; have hSC := S_ne_C; field_simp [hSC]; ring
    have hres := checkPolyCircle_sound (validGetGrid g) hpc (w2 - (⟨x, y⟩ : GInt).toScaled) 0
      (fun _ => hdw.1) (fun _ => hdw.2.1) hdw.2.2 (by simp) (by simp) (by simp)
      (fun u => Q1 1 w2 u) hF_diff
      (fun u _ => by rw [hF_eq u, sub_self, norm_zero]; simp) v hv
    have htarget : ((105 * S : Int) : ℝ) / (S : ℝ) = 105 := by push_cast; field_simp [ne_of_gt S_pos_R]
    rwa [htarget] at hres
  | splitX lo hi ihLo ihHi =>
    intro x y hx hy hchk w2 v hw2 hv
    unfold checkDoubleCritTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨_, heq⟩, hlo⟩, hhi⟩
    rcases inBox_splitX hw2 heq with hw_lo | hw_hi
    · exact ihLo _ _ _ _ hlo w2 v hw_lo hv
    · exact ihHi _ _ _ _ hhi w2 v hw_hi hv
  | splitY lo hi ihLo ihHi =>
    intro x y hx hy hchk w2 v hw2 hv
    unfold checkDoubleCritTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨_, heq⟩, hlo⟩, hhi⟩
    rcases inBox_splitY hw2 heq with hw_lo | hw_hi
    · exact ihLo _ _ _ _ hlo w2 v hw_lo hv
    · exact ihHi _ _ _ _ hhi w2 v hw_hi hv

/-- **Stage 1c Soundness (`a ∈ D \ C_+`, `‖a - 1‖ > 1/20`)**:
    Certifies `105 < ‖H8Poly a v‖` for all `a ∈ Box` with `‖a‖ ≤ 1, ¬InCplus a, 1/20 < ‖a - 1‖`, and all `‖v‖ ≤ 1`. -/
theorem checkStage1cTree_sound (t : Stage1cTree) :
    ∀ (x y hx hy : Int), checkStage1cTree x y hx hy t = true →
      ∀ (a v : ℂ), InBox x y hx hy a → ‖a‖ ≤ 1 → ¬ InCplus a → (1 / 20 : ℝ) < ‖a - 1‖ →
        ‖v‖ ≤ 1 → 105 < ‖H8Poly a v‖ := by
  induction t with
  | outDisk =>
    intro x y hx hy hchk a _ ha han _ _ _
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hmin := boxRminSq_le ha
    have hgt : (1 : ℝ) < (boxRminSq x y hx hy : ℝ) / (S : ℝ) ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos S_pos_R)]
      have : ((S * S : Int) : ℝ) < (boxRminSq x y hx hy : ℝ) := Int.cast_lt.mpr hchk.2
      push_cast at this; linarith
    have hsq : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    linarith
  | inCplus =>
    intro x y hx hy hchk a _ ha han hnotC _ _
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact absurd (boxInsideCplus_sound ha han hchk.2) hnotC
  | inBall =>
    intro x y hx hy hchk a _ ha _ _ hgt _
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hS := S_pos_R
    have hre_sub : ((x - hx - S : Int) : ℝ) / (S : ℝ) ≤ (a - 1).re ∧ (a - 1).re ≤ ((x + hx - S : Int) : ℝ) / (S : ℝ) := by
      have h1 := ha.1; have h2 := ha.2.1
      simp only [Complex.sub_re, Complex.one_re]
      push_cast at h1 h2 ⊢
      have : ((S : ℝ)) / (S : ℝ) = 1 := div_self (ne_of_gt hS)
      constructor <;> linarith [sub_div ((x : ℝ) - (hx : ℝ)) (S : ℝ) (S : ℝ), sub_div ((x : ℝ) + (hx : ℝ)) (S : ℝ) (S : ℝ)]
    set mx : Int := max (Int.ofNat (x - hx - S).natAbs) (Int.ofNat (x + hx - S).natAbs)
    set my : Int := max (Int.ofNat (y - hy).natAbs) (Int.ofNat (y + hy).natAbs)
    have hmx : |(a - 1).re| ≤ (mx : ℝ) / (S : ℝ) := interval_max_abs_ge hre_sub.1 hre_sub.2
    have hmy : |a.im| ≤ (my : ℝ) / (S : ℝ) := interval_max_abs_ge ha.2.2.1 ha.2.2.2
    have hnorm_sq : 400 * ‖a - 1‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_eq : (a - 1).im = a.im := by simp
      rw [him_eq]
      have hsqx : (a - 1).re * (a - 1).re ≤ ((mx : ℝ) / (S : ℝ)) ^ 2 := by
        have hsq : |(a - 1).re| ^ 2 = (a - 1).re * (a - 1).re := by rw [sq_abs, sq]
        nlinarith [abs_nonneg (a - 1).re]
      have hsqy : a.im * a.im ≤ ((my : ℝ) / (S : ℝ)) ^ 2 := by
        have hsq : |a.im| ^ 2 = a.im * a.im := by rw [sq_abs, sq]
        nlinarith [abs_nonneg a.im]
      have hR : ((400 * (mx * mx + my * my) : Int) : ℝ) ≤ ((S * S : Int) : ℝ) := Int.cast_le.mpr hchk.2
      push_cast at hR
      have hdiv : 400 * (((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2) ≤ 1 := by
        have hrew : 400 * (((mx : ℝ) / (S : ℝ)) ^ 2 + ((my : ℝ) / (S : ℝ)) ^ 2) =
            (400 * ((mx : ℝ) * (mx : ℝ) + (my : ℝ) * (my : ℝ))) / (S : ℝ) ^ 2 := by ring
        rw [hrew, div_le_one (sq_pos_of_pos hS)]; linarith
      linarith
    nlinarith [norm_nonneg (a - 1)]
  | leaf g =>
    intro x y hx hy hchk a v ha _ _ _ hv
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hokR, hhx⟩, hhy⟩, hpc⟩
    have hdw := inBox_dw_bounds ha hhx hhy hokR
    have hF_diff : Differentiable ℂ (fun u => H8Poly a u) := by unfold H8Poly; fun_prop
    have hF_eq : ∀ u : ℂ, H8Poly a u = polyEvalC (h8CenterList x y) u +
        polyEvalC h8BList u * (a - (⟨x, y⟩ : GInt).toScaled) + polyEvalC [] u * 0 := by
      intro u
      have h1 := h8_polyEvalC_eq x y (a - (⟨x, y⟩ : GInt).toScaled) u
      simp only [add_sub_cancel, polyEvalC, zero_mul, add_zero] at h1 ⊢
      exact h1.symm
    have hres := checkPolyCircle_sound (validGetGrid g) hpc (a - (⟨x, y⟩ : GInt).toScaled) 0
      (fun _ => hdw.1) (fun _ => hdw.2.1) hdw.2.2 (by simp) (by simp) (by simp)
      (fun u => H8Poly a u) hF_diff
      (fun u _ => by rw [hF_eq u, sub_self, norm_zero]; simp) v hv
    have htarget : ((105 * S : Int) : ℝ) / (S : ℝ) = 105 := by push_cast; field_simp [ne_of_gt S_pos_R]
    rwa [htarget] at hres
  | splitX lo hi ihLo ihHi =>
    intro x y hx hy hchk a v ha han hnotC hgt hv
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨_, heq⟩, hlo⟩, hhi⟩
    rcases inBox_splitX ha heq with ha_lo | ha_hi
    · exact ihLo _ _ _ _ hlo a v ha_lo han hnotC hgt hv
    · exact ihHi _ _ _ _ hhi a v ha_hi han hnotC hgt hv
  | splitY lo hi ihLo ihHi =>
    intro x y hx hy hchk a v ha han hnotC hgt hv
    unfold checkStage1cTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨_, heq⟩, hlo⟩, hhi⟩
    rcases inBox_splitY ha heq with ha_lo | ha_hi
    · exact ihLo _ _ _ _ hlo a v ha_lo han hnotC hgt hv
    · exact ihHi _ _ _ _ hhi a v ha_hi han hnotC hgt hv

end DualSmale
