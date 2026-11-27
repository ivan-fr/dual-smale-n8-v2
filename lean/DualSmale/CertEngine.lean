/-
  DualSmale/CertEngine.lean

  Unified, 100% pure-integer (`Int`) kernel certificate engine and formal soundness proofs
  for the Dual Smale Mean Value Conjecture in degree `n = 8`.

  Design principles:
    * Zero floating-point arithmetic, zero `native_decide`, zero external verifiers.
    * Every computable check runs purely on Lean's native GMP `Int` / `Nat` kernel primitives
      so `by decide` verifies thousands of leaves in seconds across parallel modules.
    * Every `isqrtUpper` call is self-checked (`r > 0 ∧ r * r ≥ re^2 + im^2`), making the
      soundness proof completely independent of Newton-iteration convergence.
    * One universal soundness theorem (`checkPolyCircle_sound`) certifies ALL stages:
      Stage 0 outer circle, Stage 1b (`G_8`), Double-crit (`P_1(1, w_2)`), Stage 1c (`H_8`),
      Stage 2 (`C_+ × C_-`), and Stage 3 (`C_+ × C_+`).
-/

import DualSmale.PureKernel
import DualSmale.SchurCohn

open scoped BigOperators
open Complex

namespace DualSmale

lemma S_pos_R : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num
lemma S_ne_C : (S : ℂ) ≠ 0 := by unfold S; norm_num

-- ============================================================================
-- PART 2: FORMAL COMPLEX SEMANTICS AND SOUNDNESS PROOFS
-- ============================================================================

noncomputable def GInt.toComplex (g : GInt) : ℂ :=
  ((g.re : ℝ) : ℂ) + ((g.im : ℝ) : ℂ) * Complex.I

noncomputable def GInt.toScaled (g : GInt) : ℂ :=
  g.toComplex / (S : ℂ)

@[simp] lemma GInt.toComplex_re (g : GInt) : g.toComplex.re = (g.re : ℝ) := by
  simp [GInt.toComplex]

@[simp] lemma GInt.toComplex_im (g : GInt) : g.toComplex.im = (g.im : ℝ) := by
  simp [GInt.toComplex]

lemma GInt.toComplex_add (a b : GInt) : (GInt.add a b).toComplex = a.toComplex + b.toComplex := by
  apply Complex.ext <;> simp [GInt.add, GInt.toComplex]

lemma GInt.toComplex_sub (a b : GInt) : (GInt.sub a b).toComplex = a.toComplex - b.toComplex := by
  apply Complex.ext <;> simp [GInt.sub, GInt.toComplex]

lemma GInt.toComplex_mul (a b : GInt) : (GInt.mul a b).toComplex = a.toComplex * b.toComplex := by
  apply Complex.ext <;> simp [GInt.mul, GInt.toComplex]

lemma GInt.toComplex_conj (a : GInt) : (GInt.conj a).toComplex = starRingEnd ℂ a.toComplex := by
  apply Complex.ext <;> simp [GInt.conj, GInt.toComplex]

lemma GInt.toComplex_scale (k : Int) (a : GInt) :
    (GInt.scale k a).toComplex = ((k : ℝ) : ℂ) * a.toComplex := by
  apply Complex.ext <;> simp [GInt.scale, GInt.toComplex]

lemma GInt.normSq_toReal (a : GInt) : (a.normSq : ℝ) = ‖a.toComplex‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [GInt.normSq, GInt.toComplex]

lemma GInt.norm_lt_of_normSq_lt {a b : GInt} (h : a.normSq < b.normSq) :
    ‖a.toComplex‖ < ‖b.toComplex‖ := by
  have hR : (a.normSq : ℝ) < (b.normSq : ℝ) := Int.cast_lt.mpr h
  rw [GInt.normSq_toReal, GInt.normSq_toReal] at hR
  nlinarith [norm_nonneg a.toComplex, norm_nonneg b.toComplex]

private lemma int_cast_nonneg {n : Int} (h : 0 ≤ n) : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h

lemma normUpperChecked_sound {g : GInt} {n : Int}
    (h : (normUpperChecked g).1 = true) (hn : (normUpperChecked g).2 = n) :
    ‖g.toComplex‖ ≤ (n : ℝ) ∧ 0 ≤ (n : ℝ) := by
  unfold normUpperChecked at h hn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  subst hn
  have hnn : (0 : ℝ) ≤ (normUpper g.re g.im : ℝ) := int_cast_nonneg h.1
  have hsq : ‖g.toComplex‖ ^ 2 ≤ (normUpper g.re g.im : ℝ) ^ 2 := by
    rw [← GInt.normSq_toReal, sq]
    exact_mod_cast h.2
  exact ⟨by nlinarith [norm_nonneg g.toComplex], hnn⟩

lemma cdiv_ge_div {a b : Int} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold cdiv
  have hmod := Int.emod_lt_of_pos (a + b - 1) hb
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hle : a ≤ b * ((a + b - 1) / b) := by omega
  have hR : (a : ℝ) ≤ ((b * ((a + b - 1) / b) : Int) : ℝ) := Int.cast_le.mpr hle
  push_cast at hR
  linarith

lemma ediv_le_div {a b : Int} (hb : 0 < b) : ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  have hmod := Int.emod_nonneg a (ne_of_gt hb)
  have hdiv := Int.mul_ediv_add_emod a b
  have hle : b * (a / b) ≤ a := by omega
  have hR : ((b * (a / b) : Int) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr hle
  push_cast at hR
  linarith

/-- Polynomial value of `cc : List GInt` (scaled by `1/S`) at `u : ℂ`. -/
noncomputable def polyEvalC : List GInt → ℂ → ℂ
  | [], _ => 0
  | c0 :: rest, u => c0.toScaled + u * polyEvalC rest u

lemma polyEvalC_len5 (c0 c1 c2 c3 c4 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 := by
  simp [polyEvalC]; ring

lemma polyEvalC_len6 (c0 c1 c2 c3 c4 c5 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4, c5] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 := by
  simp [polyEvalC]; ring

lemma polyEvalC_len7 (c0 c1 c2 c3 c4 c5 c6 : GInt) (u : ℂ) :
    polyEvalC [c0, c1, c2, c3, c4, c5, c6] u =
      c0.toScaled + c1.toScaled * u + c2.toScaled * u ^ 2 +
      c3.toScaled * u ^ 3 + c4.toScaled * u ^ 4 + c5.toScaled * u ^ 5 + c6.toScaled * u ^ 6 := by
  simp [polyEvalC]; ring

lemma polyEvalC_differentiable : ∀ (cc : List GInt), Differentiable ℂ (polyEvalC cc)
  | [] => differentiable_const 0
  | c0 :: rest => (differentiable_const _).add (differentiable_id.mul (polyEvalC_differentiable rest))

/-- Unscaled complex polynomial evaluation `∑ c_k u^k`. -/
noncomputable def polyEvalUnscaled : List GInt → ℂ → ℂ
  | [], _ => 0
  | c0 :: rest, u => c0.toComplex + u * polyEvalUnscaled rest u

lemma polyEvalC_eq_div_S : ∀ (cc : List GInt) (u : ℂ),
    polyEvalC cc u = polyEvalUnscaled cc u / (S : ℂ)
  | [], _ => by simp [polyEvalC, polyEvalUnscaled]
  | c0 :: rest, u => by
    simp only [polyEvalC, polyEvalUnscaled, GInt.toScaled, polyEvalC_eq_div_S rest u]
    field_simp [S_ne_C]

/-- Soundness of `schurCohn4`, `schurCohn5`, `schurCohn6`, `schurCohnList`! -/
theorem schurCohn4_sound {c0 c1 c2 c3 c4 : GInt} (h : schurCohn4 c0 c1 c2 c3 c4 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 ≠ 0 := by
  unfold schurCohn4 at h
  by_cases h4 : c0.normSq ≤ c4.normSq
  · rw [if_pos h4] at h; simp at h
  · rw [if_neg h4] at h
    set a0 := c0.conj
    set b0 := GInt.sub (GInt.mul a0 c0) (GInt.mul c4 c4.conj)
    set b1 := GInt.sub (GInt.mul a0 c1) (GInt.mul c4 c3.conj)
    set b2 := GInt.sub (GInt.mul a0 c2) (GInt.mul c4 c2.conj)
    set b3 := GInt.sub (GInt.mul a0 c3) (GInt.mul c4 c1.conj)
    by_cases h3 : b0.normSq ≤ b3.normSq
    · rw [if_pos h3] at h; simp at h
    · rw [if_neg h3] at h
      set b0c := b0.conj
      set d0 := GInt.sub (GInt.mul b0c b0) (GInt.mul b3 b3.conj)
      set d1 := GInt.sub (GInt.mul b0c b1) (GInt.mul b3 b2.conj)
      set d2 := GInt.sub (GInt.mul b0c b2) (GInt.mul b3 b1.conj)
      by_cases h2 : d0.normSq ≤ d2.normSq
      · rw [if_pos h2] at h; simp at h
      · rw [if_neg h2] at h
        simp only [gt_iff_lt, decide_eq_true_eq] at h
        apply schur_cohn_deg4 (GInt.norm_lt_of_normSq_lt (by omega))
        apply schur_cohn_deg3 (by
          simpa only [a0, b0, b3, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
            GInt.norm_lt_of_normSq_lt (by omega : b3.normSq < b0.normSq))
        apply schur_cohn_deg2 (by
          simpa only [a0, b0, b1, b2, b3, b0c, d0, d2, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
            GInt.norm_lt_of_normSq_lt (by omega : d2.normSq < d0.normSq))
        simpa only [a0, b0, b1, b2, b3, b0c, d0, d1, d2, GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using
          GInt.norm_lt_of_normSq_lt h

theorem schurCohn5_sound {c0 c1 c2 c3 c4 c5 : GInt} (h : schurCohn5 c0 c1 c2 c3 c4 c5 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 + c5.toComplex * u ^ 5 ≠ 0 := by
  unfold schurCohn5 at h
  by_cases h5 : c0.normSq ≤ c5.normSq
  · rw [if_pos h5] at h; simp at h
  · rw [if_neg h5] at h
    apply schur_cohn_deg5 (GInt.norm_lt_of_normSq_lt (by omega))
    simpa only [GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using schurCohn4_sound h

theorem schurCohn6_sound {c0 c1 c2 c3 c4 c5 c6 : GInt} (h : schurCohn6 c0 c1 c2 c3 c4 c5 c6 = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 →
      c0.toComplex + c1.toComplex * u + c2.toComplex * u ^ 2 +
      c3.toComplex * u ^ 3 + c4.toComplex * u ^ 4 + c5.toComplex * u ^ 5 + c6.toComplex * u ^ 6 ≠ 0 := by
  unfold schurCohn6 at h
  by_cases h6 : c0.normSq ≤ c6.normSq
  · rw [if_pos h6] at h; simp at h
  · rw [if_neg h6] at h
    apply schur_cohn_deg6 (GInt.norm_lt_of_normSq_lt (by omega))
    simpa only [GInt.toComplex_sub, GInt.toComplex_mul, GInt.toComplex_conj] using schurCohn5_sound h

theorem schurCohnList_sound {cc : List GInt} (h : schurCohnList cc = true) :
    ∀ u : ℂ, ‖u‖ ≤ 1 → polyEvalC cc u ≠ 0 := by
  intro u hu h0
  rw [polyEvalC_eq_div_S, div_eq_zero_iff] at h0
  rcases h0 with h0 | hS
  · match cc with
    | [c0, c1, c2, c3, c4] =>
      have hne := schurCohn4_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
    | [c0, c1, c2, c3, c4, c5] =>
      have hne := schurCohn5_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
    | [c0, c1, c2, c3, c4, c5, c6] =>
      have hne := schurCohn6_sound h u hu
      apply hne; simp only [polyEvalUnscaled] at h0; linear_combination h0
  · exact S_ne_C hS

/-- Complex unit-circle point `(a + i*b) / c` associated to a `PythPt`. -/
noncomputable def PythPt.toUnit (pt : PythPt) : ℂ :=
  (((pt.a : ℝ) : ℂ) + ((pt.b : ℝ) : ℂ) * Complex.I) / ((pt.c : ℝ) : ℂ)

lemma PythPt.norm_toUnit {pt : PythPt} (hc : 0 < pt.c) (hpyth : pt.a * pt.a + pt.b * pt.b = pt.c * pt.c) :
    ‖pt.toUnit‖ = 1 := by
  unfold PythPt.toUnit
  have hcR : (0 : ℝ) < (pt.c : ℝ) := Int.cast_pos.mpr hc
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcR)]
  have hnum : ‖(((pt.a : ℝ) : ℂ) + ((pt.b : ℝ) : ℂ) * Complex.I)‖ = (pt.c : ℝ) := by
    have hsq : ‖(((pt.a : ℝ) : ℂ) + ((pt.b : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (pt.c : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      have hR : ((pt.a * pt.a + pt.b * pt.b : Int) : ℝ) = ((pt.c * pt.c : Int) : ℝ) := by
        exact_mod_cast hpyth
      push_cast at hR; linarith
    nlinarith [norm_nonneg (((pt.a : ℝ) : ℂ) + ((pt.b : ℝ) : ℂ) * Complex.I)]
  rw [hnum, div_self (ne_of_gt hcR)]

/-- Exact correspondence between `evalPolyDerivs` and `(P, u*P', u^2*P'', c^d)` for lengths 5, 6, 7! -/
lemma evalPolyDerivs_len5 (c0 c1 c2 c3 c4 : GInt) (a b c : Int) (hc : c ≠ 0) :
    let ev := evalPolyDerivs [c0, c1, c2, c3, c4] a b c
    let u0 : ℂ := (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) / ((c : ℝ) : ℂ)
    let P0 := c0.toScaled + c1.toScaled * u0 + c2.toScaled * u0 ^ 2 + c3.toScaled * u0 ^ 3 + c4.toScaled * u0 ^ 4
    let d1 := c1.toScaled + 2 * c2.toScaled * u0 + 3 * c3.toScaled * u0 ^ 2 + 4 * c4.toScaled * u0 ^ 3
    let d2 := 2 * c2.toScaled + 6 * c3.toScaled * u0 + 12 * c4.toScaled * u0 ^ 2
    ev.2.2.2 = c ^ 4 ∧
    ev.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 4) * P0 ∧
    ev.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 4) * (u0 * d1) ∧
    ev.2.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 4) * (u0 ^ 2 * d2) := by
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hSC : (S : ℂ) ≠ 0 := S_ne_C
  have hu_eq : (⟨a, b⟩ : GInt).toComplex = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := rfl
  have hz0 : (⟨0, 0⟩ : GInt).toComplex = 0 := by simp [GInt.toComplex]
  refine ⟨by simp [evalPolyDerivs, evalPolyDerivs.go]; ring, ?_, ?_, ?_⟩ <;>
  · simp only [evalPolyDerivs, evalPolyDerivs.go, GInt.toComplex_add, GInt.toComplex_mul,
      GInt.toComplex_scale, GInt.toScaled, hu_eq, hz0]
    push_cast
    field_simp [hSC, hcC]
    try ring

lemma evalPolyDerivs_len6 (c0 c1 c2 c3 c4 c5 : GInt) (a b c : Int) (hc : c ≠ 0) :
    let ev := evalPolyDerivs [c0, c1, c2, c3, c4, c5] a b c
    let u0 : ℂ := (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) / ((c : ℝ) : ℂ)
    let P0 := c0.toScaled + c1.toScaled * u0 + c2.toScaled * u0 ^ 2 + c3.toScaled * u0 ^ 3 +
              c4.toScaled * u0 ^ 4 + c5.toScaled * u0 ^ 5
    let d1 := c1.toScaled + 2 * c2.toScaled * u0 + 3 * c3.toScaled * u0 ^ 2 +
              4 * c4.toScaled * u0 ^ 3 + 5 * c5.toScaled * u0 ^ 4
    let d2 := 2 * c2.toScaled + 6 * c3.toScaled * u0 + 12 * c4.toScaled * u0 ^ 2 +
              20 * c5.toScaled * u0 ^ 3
    ev.2.2.2 = c ^ 5 ∧
    ev.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 5) * P0 ∧
    ev.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 5) * (u0 * d1) ∧
    ev.2.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 5) * (u0 ^ 2 * d2) := by
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hSC : (S : ℂ) ≠ 0 := S_ne_C
  have hu_eq : (⟨a, b⟩ : GInt).toComplex = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := rfl
  have hz0 : (⟨0, 0⟩ : GInt).toComplex = 0 := by simp [GInt.toComplex]
  refine ⟨by simp [evalPolyDerivs, evalPolyDerivs.go]; ring, ?_, ?_, ?_⟩ <;>
  · simp only [evalPolyDerivs, evalPolyDerivs.go, GInt.toComplex_add, GInt.toComplex_mul,
      GInt.toComplex_scale, GInt.toScaled, hu_eq, hz0]
    push_cast
    field_simp [hSC, hcC]
    try ring

lemma evalPolyDerivs_len7 (c0 c1 c2 c3 c4 c5 c6 : GInt) (a b c : Int) (hc : c ≠ 0) :
    let ev := evalPolyDerivs [c0, c1, c2, c3, c4, c5, c6] a b c
    let u0 : ℂ := (((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I) / ((c : ℝ) : ℂ)
    let P0 := c0.toScaled + c1.toScaled * u0 + c2.toScaled * u0 ^ 2 + c3.toScaled * u0 ^ 3 +
              c4.toScaled * u0 ^ 4 + c5.toScaled * u0 ^ 5 + c6.toScaled * u0 ^ 6
    let d1 := c1.toScaled + 2 * c2.toScaled * u0 + 3 * c3.toScaled * u0 ^ 2 +
              4 * c4.toScaled * u0 ^ 3 + 5 * c5.toScaled * u0 ^ 4 + 6 * c6.toScaled * u0 ^ 5
    let d2 := 2 * c2.toScaled + 6 * c3.toScaled * u0 + 12 * c4.toScaled * u0 ^ 2 +
              20 * c5.toScaled * u0 ^ 3 + 30 * c6.toScaled * u0 ^ 4
    ev.2.2.2 = c ^ 6 ∧
    ev.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 6) * P0 ∧
    ev.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 6) * (u0 * d1) ∧
    ev.2.2.1.toComplex = ((S : ℂ) * ((c : ℝ) : ℂ) ^ 6) * (u0 ^ 2 * d2) := by
  have hcC : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hSC : (S : ℂ) ≠ 0 := S_ne_C
  have hu_eq : (⟨a, b⟩ : GInt).toComplex = ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := rfl
  have hz0 : (⟨0, 0⟩ : GInt).toComplex = 0 := by simp [GInt.toComplex]
  refine ⟨by simp [evalPolyDerivs, evalPolyDerivs.go]; ring, ?_, ?_, ?_⟩ <;>
  · simp only [evalPolyDerivs, evalPolyDerivs.go, GInt.toComplex_add, GInt.toComplex_mul,
      GInt.toComplex_scale, GInt.toScaled, hu_eq, hz0]
    push_cast
    field_simp [hSC, hcC]
    try ring

/-- Second-order arc variation bound for a degree-`≤ 6` polynomial on the unit circle `‖u‖ = ‖u0‖ = 1`:
    `‖g(u) - g(u0)‖ ≤ ‖g'(u0)‖ * d + (L2 / 2) * d^2` where `L2 = ∑_{k=2}^6 k(k-1) ‖a_k‖`! -/
theorem poly6_arc_deriv_bound (a0 a1 a2 a3 a4 a5 a6 u0 u : ℂ) {d : ℝ}
    (hu0 : ‖u0‖ = 1) (hu : ‖u‖ = 1) (hd : ‖u - u0‖ ≤ d) (hd_nn : 0 ≤ d) :
    let g := a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 + a4 * u ^ 4 + a5 * u ^ 5 + a6 * u ^ 6
    let g0 := a0 + a1 * u0 + a2 * u0 ^ 2 + a3 * u0 ^ 3 + a4 * u0 ^ 4 + a5 * u0 ^ 5 + a6 * u0 ^ 6
    let g1 := a1 + 2 * a2 * u0 + 3 * a3 * u0 ^ 2 + 4 * a4 * u0 ^ 3 + 5 * a5 * u0 ^ 4 + 6 * a6 * u0 ^ 5
    let L2 := 2 * ‖a2‖ + 6 * ‖a3‖ + 12 * ‖a4‖ + 20 * ‖a5‖ + 30 * ‖a6‖
    ‖g - g0‖ ≤ ‖g1‖ * d + (L2 / 2) * d ^ 2 := by
  intro g g0 g1 L2
  set h : ℂ := u - u0
  have hu_eq : u = u0 + h := by dsimp only [h]; ring
  set R2 : ℂ := h ^ 2 * (a2 + a3 * (2 * u0 + u) +
      a4 * (3 * u0 ^ 2 + 2 * u0 * u + u ^ 2) +
      a5 * (4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2 + u ^ 3) +
      a6 * (5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2 + 2 * u0 * u ^ 3 + u ^ 4))
  have hdiff : g - g0 = g1 * h + R2 := by
    dsimp only [g, g0, g1, R2]; rw [hu_eq]; ring
  have h3 : ‖2 * u0 + u‖ ≤ 3 := by
    calc ‖2 * u0 + u‖ ≤ ‖2 * u0‖ + ‖u‖ := norm_add_le _ _
      _ = 2 * ‖u0‖ + ‖u‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ = 3 := by rw [hu0, hu]; norm_num
  have h4 : ‖3 * u0 ^ 2 + 2 * u0 * u + u ^ 2‖ ≤ 6 := by
    have t1 := norm_add_le (3 * u0 ^ 2 + 2 * u0 * u) (u ^ 2)
    have t2 := norm_add_le (3 * u0 ^ 2) (2 * u0 * u)
    simp only [norm_mul, norm_pow, hu0, hu, one_pow, mul_one,
      show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num] at t1 t2
    linarith
  have h5 : ‖4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2 + u ^ 3‖ ≤ 10 := by
    have t1 := norm_add_le (4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2) (u ^ 3)
    have t2 := norm_add_le (4 * u0 ^ 3 + 3 * u0 ^ 2 * u) (2 * u0 * u ^ 2)
    have t3 := norm_add_le (4 * u0 ^ 3) (3 * u0 ^ 2 * u)
    simp only [norm_mul, norm_pow, hu0, hu, one_pow, mul_one,
      show ‖(4 : ℂ)‖ = 4 by norm_num, show ‖(3 : ℂ)‖ = 3 by norm_num,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at t1 t2 t3
    linarith
  have h6 : ‖5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2 + 2 * u0 * u ^ 3 + u ^ 4‖ ≤ 15 := by
    have t1 := norm_add_le (5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2 + 2 * u0 * u ^ 3) (u ^ 4)
    have t2 := norm_add_le (5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2) (2 * u0 * u ^ 3)
    have t3 := norm_add_le (5 * u0 ^ 4 + 4 * u0 ^ 3 * u) (3 * u0 ^ 2 * u ^ 2)
    have t4 := norm_add_le (5 * u0 ^ 4) (4 * u0 ^ 3 * u)
    simp only [norm_mul, norm_pow, hu0, hu, one_pow, mul_one,
      show ‖(5 : ℂ)‖ = 5 by norm_num, show ‖(4 : ℂ)‖ = 4 by norm_num,
      show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num] at t1 t2 t3 t4
    linarith
  have hR2 : ‖R2‖ ≤ (L2 / 2) * d ^ 2 := by
    dsimp only [R2]
    rw [norm_mul, norm_pow]
    have hinner : ‖a2 + a3 * (2 * u0 + u) + a4 * (3 * u0 ^ 2 + 2 * u0 * u + u ^ 2) +
        a5 * (4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2 + u ^ 3) +
        a6 * (5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2 + 2 * u0 * u ^ 3 + u ^ 4)‖ ≤ L2 / 2 := by
      have t1 := norm_add_le (a2 + a3 * (2 * u0 + u) + a4 * (3 * u0 ^ 2 + 2 * u0 * u + u ^ 2) +
          a5 * (4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2 + u ^ 3))
          (a6 * (5 * u0 ^ 4 + 4 * u0 ^ 3 * u + 3 * u0 ^ 2 * u ^ 2 + 2 * u0 * u ^ 3 + u ^ 4))
      have t2 := norm_add_le (a2 + a3 * (2 * u0 + u) + a4 * (3 * u0 ^ 2 + 2 * u0 * u + u ^ 2))
          (a5 * (4 * u0 ^ 3 + 3 * u0 ^ 2 * u + 2 * u0 * u ^ 2 + u ^ 3))
      have t3 := norm_add_le (a2 + a3 * (2 * u0 + u)) (a4 * (3 * u0 ^ 2 + 2 * u0 * u + u ^ 2))
      have t4 := norm_add_le a2 (a3 * (2 * u0 + u))
      simp only [norm_mul] at t1 t2 t3 t4
      dsimp only [L2]
      nlinarith [norm_nonneg a3, norm_nonneg a4, norm_nonneg a5, norm_nonneg a6]
    have hh2 : ‖h‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg h]
    have hL2_nn : 0 ≤ L2 / 2 := by dsimp only [L2]; positivity
    calc ‖h‖ ^ 2 * _ ≤ d ^ 2 * (L2 / 2) := mul_le_mul hh2 hinner (norm_nonneg _) (sq_nonneg d)
      _ = (L2 / 2) * d ^ 2 := by ring
  rw [hdiff]
  calc ‖g1 * h + R2‖ ≤ ‖g1 * h‖ + ‖R2‖ := norm_add_le _ _
    _ = ‖g1‖ * ‖h‖ + ‖R2‖ := by rw [norm_mul]
    _ ≤ ‖g1‖ * d + (L2 / 2) * d ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg g1), hR2]

/-- Valid unit-circle Pythagorean grid predicate (semantic specification). -/
def ValidUnitGrid (grid : List PythPt) : Prop :=
  (∀ pt ∈ grid, 0 < pt.c ∧ 0 ≤ pt.du ∧ pt.a * pt.a + pt.b * pt.b = pt.c * pt.c) ∧
  (∀ u : ℂ, ‖u‖ = 1 → ∃ pt ∈ grid, ‖u - pt.toUnit‖ ≤ (pt.du : ℝ) / (S : ℝ))

/-- Computable checker that a Q1 Pythagorean list + 4-quadrant `grid` satisfies `ValidUnitGrid`! -/
def checkQ1Chain : List (Int × Int × Int) → Bool
  | [] => false
  | [(a, b, c)] => a == 0 && b == 1 && c == 1
  | (a1, b1, c1) :: (a2, b2, c2) :: rest =>
    0 <= a1 && 0 <= b1 && 0 < c1 && a1 * a1 + b1 * b1 == c1 * c1 &&
    0 <= a2 && 0 <= b2 && 0 < c2 && a2 * a2 + b2 * b2 == c2 * c2 &&
    b1 * c2 <= b2 * c1 &&
    (a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2 <= (c1 * c2) ^ 2 &&
    checkQ1Chain ((a2, b2, c2) :: rest)

def checkQ1MatchesGrid (q1 : List (Int × Int × Int)) (grid : List PythPt) : Bool :=
  let rec hasPt (a b c duMinSqDen duMinSqNum : Int) : Bool :=
    grid.any fun pt =>
      pt.a == a && pt.b == b && pt.c == c && 0 <= pt.du &&
      duMinSqNum * S * S <= pt.du * pt.du * duMinSqDen
  let rec checkAdj : List (Int × Int × Int) → Bool
    | [] => true
    | [_] => true
    | (a1, b1, c1) :: (a2, b2, c2) :: rest =>
      let dx := a2 * c1 - a1 * c2
      let dy := b2 * c1 - b1 * c2
      let num := 53 * 53 * (dx * dx + dy * dy)
      let den := 100 * 100 * (c1 * c2) * (c1 * c2)
      -- Both endpoints in all 4 rotated quadrants must appear in `grid` with sufficient `du`!
      hasPt a1 b1 c1 den num && hasPt (-b1) a1 c1 den num &&
      hasPt (-a1) (-b1) c1 den num && hasPt b1 (-a1) c1 den num &&
      hasPt a2 b2 c2 den num && hasPt (-b2) a2 c2 den num &&
      hasPt (-a2) (-b2) c2 den num && hasPt b2 (-a2) c2 den num &&
      checkAdj ((a2, b2, c2) :: rest)
  (match q1 with | (1, 0, 1) :: _ => true | _ => false) &&
  checkQ1Chain q1 &&
  checkAdj q1 &&
  grid.all fun pt => 0 < pt.c && 0 <= pt.du && pt.a * pt.a + pt.b * pt.b == pt.c * pt.c

/-- Soundness of `checkQ1MatchesGrid`: proves `ValidUnitGrid grid` with ZERO trigonometry! -/
theorem checkQ1MatchesGrid_sound {q1 : List (Int × Int × Int)} {grid : List PythPt}
    (h : checkQ1MatchesGrid q1 grid = true) : ValidUnitGrid grid := by
  unfold checkQ1MatchesGrid at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hstart, hchain⟩, hadj⟩, hgrid_all⟩
  have hgrid_ok : ∀ pt ∈ grid, 0 < pt.c ∧ 0 ≤ pt.du ∧ pt.a * pt.a + pt.b * pt.b = pt.c * pt.c := by
    intro pt hpt
    have := List.all_eq_true.mp hgrid_all pt hpt
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  refine ⟨hgrid_ok, ?_⟩
  -- Helper: from `checkQ1Chain` and `checkAdj`, every Q1 point w lies within du/S of some rotated grid point!
  have hq1_cover : ∀ (L : List (Int × Int × Int)),
      checkQ1Chain L = true →
      checkQ1MatchesGrid.checkAdj grid L = true →
      L ≠ [(0, 1, 1)] →
      ∀ (q w : ℂ), (q = 1 ∨ q = Complex.I ∨ q = -1 ∨ q = -Complex.I) →
      ‖w‖ = 1 → 0 ≤ w.re → 0 ≤ w.im →
      ∀ (a0 b0 c0 : Int), L.head? = some (a0, b0, c0) →
      (b0 : ℝ) / (c0 : ℝ) ≤ w.im →
      ∃ pt ∈ grid, ‖q * w - pt.toUnit‖ ≤ (pt.du : ℝ) / (S : ℝ) := by
    intro L
    induction L with
    | nil => intro hc; simp [checkQ1Chain] at hc
    | cons p rest ih =>
      rcases p with ⟨a1, b1, c1⟩
      cases rest with
      | nil =>
        intro hc _ hne
        simp only [checkQ1Chain, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
        exact absurd rfl hne
      | cons p2 tail =>
        rcases p2 with ⟨a2, b2, c2⟩
        intro hc ha _ q w hq hw hre him a0 b0 c0 hhead hy0
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
        rcases hhead with ⟨rfl, rfl, rfl⟩
        simp only [checkQ1Chain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, hb1⟩, hc1⟩, hpy1⟩, ha2⟩, hb2⟩, hc2⟩, hpy2⟩, hmono⟩, hch⟩, hchain_rest⟩
        simp only [checkQ1MatchesGrid.checkAdj, Bool.and_eq_true] at ha
        rcases ha with ⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, h2a⟩, h2b⟩, h2c⟩, h2d⟩, hadj_rest⟩
        have hc1R : (0 : ℝ) < (c1 : ℝ) := Int.cast_pos.mpr hc1
        have hc2R : (0 : ℝ) < (c2 : ℝ) := Int.cast_pos.mpr hc2
        by_cases hle : w.im ≤ (b2 : ℝ) / (c2 : ℝ)
        · -- w lies on the arc between u1 = (a1+ib1)/c1 and u2 = (a2+ib2)/c2!
          set u1 : ℂ := (((a1 : ℝ) : ℂ) + ((b1 : ℝ) : ℂ) * Complex.I) / ((c1 : ℝ) : ℂ)
          set u2 : ℂ := (((a2 : ℝ) : ℂ) + ((b2 : ℝ) : ℂ) * Complex.I) / ((c2 : ℝ) : ℂ)
          have hu1 : ‖u1‖ = 1 := PythPt.norm_toUnit (pt := ⟨a1, b1, c1, 0⟩) hc1 hpy1
          have hu2 : ‖u2‖ = 1 := PythPt.norm_toUnit (pt := ⟨a2, b2, c2, 0⟩) hc2 hpy2
          have hu1_re : u1.re = (a1 : ℝ) / (c1 : ℝ) := by
            simp [u1, Complex.div_ofReal_re]
          have hu1_im : u1.im = (b1 : ℝ) / (c1 : ℝ) := by
            simp [u1, Complex.div_ofReal_im]
          have hu2_re : u2.re = (a2 : ℝ) / (c2 : ℝ) := by
            simp [u2, Complex.div_ofReal_re]
          have hu2_im : u2.im = (b2 : ℝ) / (c2 : ℝ) := by
            simp [u2, Complex.div_ofReal_im]
          have hx_le : u2.re ≤ w.re ∧ w.re ≤ u1.re := by
            have hs0 : w.re ^ 2 + w.im ^ 2 = 1 := by
              have := Complex.normSq_eq_norm_sq w; rw [hw, Complex.normSq_apply] at this; linarith
            have hs1 : u1.re ^ 2 + u1.im ^ 2 = 1 := by
              have := Complex.normSq_eq_norm_sq u1; rw [hu1, Complex.normSq_apply] at this; linarith
            have hs2 : u2.re ^ 2 + u2.im ^ 2 = 1 := by
              have := Complex.normSq_eq_norm_sq u2; rw [hu2, Complex.normSq_apply] at this; linarith
            have hu1_re_nn : 0 ≤ u1.re := by rw [hu1_re]; exact div_nonneg (int_cast_nonneg ha1) (le_of_lt hc1R)
            have hu2_re_nn : 0 ≤ u2.re := by rw [hu2_re]; exact div_nonneg (int_cast_nonneg ha2) (le_of_lt hc2R)
            have hu1_im_nn : 0 ≤ u1.im := by rw [hu1_im]; exact div_nonneg (int_cast_nonneg hb1) (le_of_lt hc1R)
            have hu2_im_nn : 0 ≤ u2.im := by rw [hu2_im]; exact div_nonneg (int_cast_nonneg hb2) (le_of_lt hc2R)
            constructor <;> nlinarith [hu1_im, hu2_im]
          have hchord_sq : ‖u2 - u1‖ ^ 2 =
              (((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2 : Int) : ℝ) / (((c1 * c2) ^ 2 : Int) : ℝ) := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, hu1_re, hu1_im, hu2_re, hu2_im]
            push_cast
            field_simp [ne_of_gt hc1R, ne_of_gt hc2R]
          have hchord : ‖u2 - u1‖ ≤ 1 := by
            have h1 : ‖u2 - u1‖ ^ 2 ≤ 1 := by
              rw [hchord_sq, div_le_one (by positivity)]
              exact_mod_cast hch
            nlinarith [norm_nonneg (u2 - u1)]
          -- Helper to extract matching rotated grid point!
          have hpick : ∀ (ax bx cx : Int) (u_ref : ℂ),
              u_ref = (((ax : ℝ) : ℂ) + ((bx : ℝ) : ℂ) * Complex.I) / ((cx : ℝ) : ℂ) →
              ‖w - u_ref‖ ≤ (53 / 100 : ℝ) * ‖u2 - u1‖ →
              checkQ1MatchesGrid.hasPt grid ax bx cx (100 * 100 * (c1 * c2) * (c1 * c2))
                (53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2)) = true →
              checkQ1MatchesGrid.hasPt grid (-bx) ax cx (100 * 100 * (c1 * c2) * (c1 * c2))
                (53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2)) = true →
              checkQ1MatchesGrid.hasPt grid (-ax) (-bx) cx (100 * 100 * (c1 * c2) * (c1 * c2))
                (53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2)) = true →
              checkQ1MatchesGrid.hasPt grid bx (-ax) cx (100 * 100 * (c1 * c2) * (c1 * c2))
                (53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2)) = true →
              ∃ pt ∈ grid, ‖q * w - pt.toUnit‖ ≤ (pt.du : ℝ) / (S : ℝ) := by
            intro ax bx cx u_ref huref hdist hp1 hp2 hp3 hp4
            have hfrom : ∀ (ra rb : Int),
                q * u_ref = (((ra : ℝ) : ℂ) + ((rb : ℝ) : ℂ) * Complex.I) / ((cx : ℝ) : ℂ) →
                ‖q‖ = 1 →
                checkQ1MatchesGrid.hasPt grid ra rb cx (100 * 100 * (c1 * c2) * (c1 * c2))
                  (53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2)) = true →
                ∃ pt ∈ grid, ‖q * w - pt.toUnit‖ ≤ (pt.du : ℝ) / (S : ℝ) := by
              intro ra rb hqu hqn hhas
              unfold checkQ1MatchesGrid.hasPt at hhas
              rw [List.any_eq_true] at hhas
              rcases hhas with ⟨pt, hpt_mem, hpt_eq⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpt_eq
              rcases hpt_eq with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hdu_nn⟩, hdu_sq⟩
              refine ⟨pt, hpt_mem, ?_⟩
              have hpt_u : pt.toUnit = q * u_ref := by rw [hqu]; rfl
              rw [hpt_u, ← mul_sub, norm_mul, hqn, one_mul]
              refine hdist.trans ?_
              have hdu_le : ((53 / 100 : ℝ) * ‖u2 - u1‖) ^ 2 ≤ ((pt.du : ℝ) / (S : ℝ)) ^ 2 := by
                rw [mul_pow, hchord_sq]
                have hS := S_pos_R
                have hlhs : (53 / 100 : ℝ) ^ 2 *
                    ((((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2 : Int) : ℝ) /
                      (((c1 * c2) ^ 2 : Int) : ℝ)) =
                    (53 * 53 * (((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2 : Int) : ℝ)) /
                    (100 * 100 * (((c1 * c2) ^ 2 : Int) : ℝ)) := by ring
                rw [hlhs, div_pow, div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
                have hR : ((53 * 53 * ((a2 * c1 - a1 * c2) ^ 2 + (b2 * c1 - b1 * c2) ^ 2) * S * S : Int) : ℝ) ≤
                    ((pt.du * pt.du * (100 * 100 * (c1 * c2) * (c1 * c2)) : Int) : ℝ) := Int.cast_le.mpr hdu_sq
                push_cast at hR ⊢
                linarith
              have hduR : 0 ≤ (pt.du : ℝ) / (S : ℝ) := div_nonneg (int_cast_nonneg hdu_nn) (le_of_lt S_pos_R)
              nlinarith [norm_nonneg (u2 - u1)]
            rcases hq with rfl | rfl | rfl | rfl
            · exact hfrom ax bx (by rw [one_mul, huref]) (by simp) hp1
            · exact hfrom (-bx) ax (by rw [huref]; push_cast; ring_nf; simp [Complex.I_sq]; ring) (by simp) hp2
            · exact hfrom (-ax) (-bx) (by rw [huref]; push_cast; ring) (by simp) hp3
            · exact hfrom bx (-ax) (by rw [huref]; push_cast; ring_nf; simp [Complex.I_sq]) (by simp) hp4
          rcases unit_circle_arc_chord_bound hw hu1 hu2 hx_le.1 hx_le.2 (by rw [hu1_im]; exact hy0)
              (by rw [hu2_im]; exact hle) hchord with h1 | h2
          · exact hpick a1 b1 c1 u1 rfl h1 (by simpa [sq] using h1a) (by simpa [sq] using h1b)
              (by simpa [sq] using h1c) (by simpa [sq] using h1d)
          · exact hpick a2 b2 c2 u2 rfl h2 (by simpa [sq] using h2a) (by simpa [sq] using h2b)
              (by simpa [sq] using h2c) (by simpa [sq] using h2d)
        · -- Recurse on (p2 :: tail) with strict b2/c2 < w.im!
          push Not at hle
          -- Notice: if tail = [], then p2 = (0, 1, 1), so b2/c2 = 1 < w.im, impossible!
          cases tail with
          | nil =>
            simp only [checkQ1Chain, Bool.and_eq_true, beq_iff_eq] at hchain_rest
            rcases hchain_rest with ⟨⟨rfl, rfl⟩, rfl⟩
            have hw_im_le : w.im ≤ 1 := by
              have := Complex.abs_im_le_norm w; rw [hw] at this; exact (abs_le.mp this).2
            norm_num at hle; linarith
          | cons p3 tail' =>
            exact ih hchain_rest hadj_rest (by simp) q w hq hw hre him a2 b2 c2 rfl (le_of_lt hle)
  intro u hu
  rcases unit_circle_quadrant_decomp hu with ⟨q, w, hq, hu_eq, hw, hre, him⟩
  rw [hu_eq]
  cases q1 with
  | nil => simp at hstart
  | cons p0 rest =>
    rcases p0 with ⟨a0, b0, c0⟩
    match a0, b0, c0 with
    | 1, 0, 1 =>
      exact hq1_cover ((1, 0, 1) :: rest) hchain hadj (by simp) q w hq hw hre him 1 0 1 rfl (by simpa using him)
    | a0, b0, c0 =>
      -- unreachable since hstart matches (1, 0, 1)
      have : (match (a0, b0, c0) :: rest with | (1, 0, 1) :: _ => true | _ => false) = true := hstart
      split at this
      · rename_i heq; simp only [List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        exact hq1_cover ((1, 0, 1) :: rest) hchain hadj (by simp) q w hq hw hre him 1 0 1 rfl (by simpa using him)
      · simp at this


private def getC (l : List GInt) (i : Nat) : GInt := l.getD i ⟨0, 0⟩
private lemma S_pos_I : (0 : Int) < S := by unfold S; omega

private lemma norm_toScaled (g : GInt) : ‖g.toScaled‖ = ‖g.toComplex‖ / (S : ℝ) := by
  unfold GInt.toScaled
  rw [norm_div]
  have hS : ‖(S : ℂ)‖ = (S : ℝ) := by
    have : (S : ℂ) = ((S : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt S_pos_R)]
  rw [hS]

private lemma evalPolyDerivs_cd_of_len (l : List GInt) (a b c : Int) (hc : c ≠ 0) :
    (l.length = 5 → (evalPolyDerivs l a b c).2.2.2 = c ^ 4) ∧
    (l.length = 6 → (evalPolyDerivs l a b c).2.2.2 = c ^ 5) ∧
    (l.length = 7 → (evalPolyDerivs l a b c).2.2.2 = c ^ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h5
    match l with
    | [c0, c1, c2, c3, c4] => exact (evalPolyDerivs_len5 c0 c1 c2 c3 c4 a b c hc).1
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5
  · intro h6
    match l with
    | [c0, c1, c2, c3, c4, c5] => exact (evalPolyDerivs_len6 c0 c1 c2 c3 c4 c5 a b c hc).1
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h6
  · intro h7
    match l with
    | [c0, c1, c2, c3, c4, c5, c6] => exact (evalPolyDerivs_len7 c0 c1 c2 c3 c4 c5 c6 a b c hc).1
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h7

private lemma schurCohnList_len {cc : List GInt} (h : schurCohnList cc = true) :
    cc.length = 5 ∨ cc.length = 6 ∨ cc.length = 7 := by
  match cc with
  | [_, _, _, _, _] => exact Or.inl rfl
  | [_, _, _, _, _, _] => exact Or.inr (Or.inl rfl)
  | [_, _, _, _, _, _, _] => exact Or.inr (Or.inr rfl)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [schurCohnList] at h

private lemma evalPolyDerivs_padded_L3 (cc : List GInt) (pt : PythPt)
    (hsc : schurCohnList cc = true) (hL3 : (computeL3 cc).1 = true) (hc : 0 < pt.c) :
    let ev := evalPolyDerivs cc pt.a pt.b pt.c
    let K : ℝ := (S : ℝ) * (ev.2.2.2 : ℝ)
    let c0 := (getC cc 0).toScaled; let c1 := (getC cc 1).toScaled
    let c2 := (getC cc 2).toScaled; let c3 := (getC cc 3).toScaled
    let c4 := (getC cc 4).toScaled; let c5 := (getC cc 5).toScaled
    let c6 := (getC cc 6).toScaled
    (∀ z : ℂ, polyEvalC cc z = c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6) ∧
    ev.1.toComplex = ((K : ℝ) : ℂ) * (c0 + c1 * pt.toUnit + c2 * pt.toUnit ^ 2 + c3 * pt.toUnit ^ 3 +
      c4 * pt.toUnit ^ 4 + c5 * pt.toUnit ^ 5 + c6 * pt.toUnit ^ 6) ∧
    ev.2.1.toComplex = ((K : ℝ) : ℂ) * (pt.toUnit * (c1 + 2 * c2 * pt.toUnit + 3 * c3 * pt.toUnit ^ 2 +
      4 * c4 * pt.toUnit ^ 3 + 5 * c5 * pt.toUnit ^ 4 + 6 * c6 * pt.toUnit ^ 5)) ∧
    ev.2.2.1.toComplex = ((K : ℝ) : ℂ) * (pt.toUnit ^ 2 * (2 * c2 + 6 * c3 * pt.toUnit +
      12 * c4 * pt.toUnit ^ 2 + 20 * c5 * pt.toUnit ^ 3 + 30 * c6 * pt.toUnit ^ 4)) ∧
    6 * ‖c3‖ + 24 * ‖c4‖ + 60 * ‖c5‖ + 120 * ‖c6‖ ≤ ((computeL3 cc).2 : ℝ) / (S : ℝ) := by
  have hS_pos := S_pos_R
  have hzero_sc : (⟨0, 0⟩ : GInt).toScaled = 0 := by simp [GInt.toScaled, GInt.toComplex]
  match cc with
  | [c0, c1, c2, c3, c4] =>
    have hev := evalPolyDerivs_len5 c0 c1 c2 c3 c4 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * ((evalPolyDerivs [c0, c1, c2, c3, c4] pt.a pt.b pt.c).2.2.2 : ℝ) : ℝ) : ℂ) =
        (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 4 := by rw [hev.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, hzero_sc, polyEvalC_len5],
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.2.2, ?_⟩
    simp only [computeL3, Bool.and_eq_true] at hL3 ⊢
    have hn3 := normUpperChecked_sound hL3.1 rfl
    have hn4 := normUpperChecked_sound hL3.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, hzero_sc, norm_zero, mul_zero, add_zero, norm_toScaled]
    push_cast
    have hdiv : 6 * (‖c3.toComplex‖ / (S : ℝ)) + 24 * (‖c4.toComplex‖ / (S : ℝ)) =
        (6 * ‖c3.toComplex‖ + 24 * ‖c4.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn3.1, hn4.1]) (le_of_lt hS_pos)
  | [c0, c1, c2, c3, c4, c5] =>
    have hev := evalPolyDerivs_len6 c0 c1 c2 c3 c4 c5 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * ((evalPolyDerivs [c0, c1, c2, c3, c4, c5] pt.a pt.b pt.c).2.2.2 : ℝ) : ℝ) : ℂ) =
        (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 5 := by rw [hev.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, hzero_sc, polyEvalC_len6],
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hev.2.2.2, ?_⟩
    simp only [computeL3, Bool.and_eq_true] at hL3 ⊢
    have hn3 := normUpperChecked_sound hL3.1.1 rfl
    have hn4 := normUpperChecked_sound hL3.1.2 rfl
    have hn5 := normUpperChecked_sound hL3.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, hzero_sc, norm_zero, mul_zero, add_zero, norm_toScaled]
    push_cast
    have hdiv : 6 * (‖c3.toComplex‖ / (S : ℝ)) + 24 * (‖c4.toComplex‖ / (S : ℝ)) + 60 * (‖c5.toComplex‖ / (S : ℝ)) =
        (6 * ‖c3.toComplex‖ + 24 * ‖c4.toComplex‖ + 60 * ‖c5.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn3.1, hn4.1, hn5.1]) (le_of_lt hS_pos)
  | [c0, c1, c2, c3, c4, c5, c6] =>
    have hev := evalPolyDerivs_len7 c0 c1 c2 c3 c4 c5 c6 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * ((evalPolyDerivs [c0, c1, c2, c3, c4, c5, c6] pt.a pt.b pt.c).2.2.2 : ℝ) : ℝ) : ℂ) =
        (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 6 := by rw [hev.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, polyEvalC_len7],
      by rw [hK_eq]; simpa [getC, PythPt.toUnit] using hev.2.1,
      by rw [hK_eq]; simpa [getC, PythPt.toUnit] using hev.2.2.1,
      by rw [hK_eq]; simpa [getC, PythPt.toUnit] using hev.2.2.2, ?_⟩
    simp only [computeL3, Bool.and_eq_true] at hL3 ⊢
    have hn3 := normUpperChecked_sound hL3.1.1.1 rfl
    have hn4 := normUpperChecked_sound hL3.1.1.2 rfl
    have hn5 := normUpperChecked_sound hL3.1.2 rfl
    have hn6 := normUpperChecked_sound hL3.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, norm_toScaled]
    push_cast
    have hdiv : 6 * (‖c3.toComplex‖ / (S : ℝ)) + 24 * (‖c4.toComplex‖ / (S : ℝ)) +
        60 * (‖c5.toComplex‖ / (S : ℝ)) + 120 * (‖c6.toComplex‖ / (S : ℝ)) =
        (6 * ‖c3.toComplex‖ + 24 * ‖c4.toComplex‖ + 60 * ‖c5.toComplex‖ + 120 * ‖c6.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn3.1, hn4.1, hn5.1, hn6.1]) (le_of_lt hS_pos)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [schurCohnList] at hsc

private lemma evalPolyDerivs_padded_L2 (g_cc : List GInt) (pt : PythPt) (cd : Int)
    (hlen : g_cc.length = 5 ∨ g_cc.length = 6 ∨ g_cc.length = 7)
    (hcd_eq : (evalPolyDerivs g_cc pt.a pt.b pt.c).2.2.2 = cd)
    (hL2 : (computeL2 g_cc).1 = true) (hc : 0 < pt.c) :
    let evg := evalPolyDerivs g_cc pt.a pt.b pt.c
    let K : ℝ := (S : ℝ) * (cd : ℝ)
    let a0 := (getC g_cc 0).toScaled; let a1 := (getC g_cc 1).toScaled
    let a2 := (getC g_cc 2).toScaled; let a3 := (getC g_cc 3).toScaled
    let a4 := (getC g_cc 4).toScaled; let a5 := (getC g_cc 5).toScaled
    let a6 := (getC g_cc 6).toScaled
    (∀ z : ℂ, polyEvalC g_cc z = a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 + a4 * z ^ 4 + a5 * z ^ 5 + a6 * z ^ 6) ∧
    evg.1.toComplex = ((K : ℝ) : ℂ) * polyEvalC g_cc pt.toUnit ∧
    evg.2.1.toComplex = ((K : ℝ) : ℂ) * (pt.toUnit * (a1 + 2 * a2 * pt.toUnit +
      3 * a3 * pt.toUnit ^ 2 + 4 * a4 * pt.toUnit ^ 3 + 5 * a5 * pt.toUnit ^ 4 + 6 * a6 * pt.toUnit ^ 5)) ∧
    2 * ‖a2‖ + 6 * ‖a3‖ + 12 * ‖a4‖ + 20 * ‖a5‖ + 30 * ‖a6‖ ≤ ((computeL2 g_cc).2 : ℝ) / (S : ℝ) := by
  have hS_pos := S_pos_R
  have hzero_sc : (⟨0, 0⟩ : GInt).toScaled = 0 := by simp [GInt.toScaled, GInt.toComplex]
  match g_cc with
  | [a0, a1, a2, a3, a4] =>
    have hevg := evalPolyDerivs_len5 a0 a1 a2 a3 a4 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * (cd : ℝ) : ℝ) : ℂ) = (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 4 := by
      rw [← hcd_eq, hevg.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, hzero_sc, polyEvalC_len5],
      by rw [hK_eq, polyEvalC_len5]; simpa [PythPt.toUnit] using hevg.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hevg.2.2.1, ?_⟩
    simp only [computeL2, Bool.and_eq_true] at hL2 ⊢
    have hn2 := normUpperChecked_sound hL2.1.1 rfl
    have hn3 := normUpperChecked_sound hL2.1.2 rfl
    have hn4 := normUpperChecked_sound hL2.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, hzero_sc, norm_zero, mul_zero, add_zero, norm_toScaled]
    push_cast
    have hdiv : 2 * (‖a2.toComplex‖ / (S : ℝ)) + 6 * (‖a3.toComplex‖ / (S : ℝ)) + 12 * (‖a4.toComplex‖ / (S : ℝ)) =
        (2 * ‖a2.toComplex‖ + 6 * ‖a3.toComplex‖ + 12 * ‖a4.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn2.1, hn3.1, hn4.1]) (le_of_lt hS_pos)
  | [a0, a1, a2, a3, a4, a5] =>
    have hevg := evalPolyDerivs_len6 a0 a1 a2 a3 a4 a5 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * (cd : ℝ) : ℝ) : ℂ) = (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 5 := by
      rw [← hcd_eq, hevg.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, hzero_sc, polyEvalC_len6],
      by rw [hK_eq, polyEvalC_len6]; simpa [PythPt.toUnit] using hevg.2.1,
      by rw [hK_eq]; simpa [getC, hzero_sc, PythPt.toUnit] using hevg.2.2.1, ?_⟩
    simp only [computeL2, Bool.and_eq_true] at hL2 ⊢
    have hn2 := normUpperChecked_sound hL2.1.1.1 rfl
    have hn3 := normUpperChecked_sound hL2.1.1.2 rfl
    have hn4 := normUpperChecked_sound hL2.1.2 rfl
    have hn5 := normUpperChecked_sound hL2.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, hzero_sc, norm_zero, mul_zero, add_zero, norm_toScaled]
    push_cast
    have hdiv : 2 * (‖a2.toComplex‖ / (S : ℝ)) + 6 * (‖a3.toComplex‖ / (S : ℝ)) +
        12 * (‖a4.toComplex‖ / (S : ℝ)) + 20 * (‖a5.toComplex‖ / (S : ℝ)) =
        (2 * ‖a2.toComplex‖ + 6 * ‖a3.toComplex‖ + 12 * ‖a4.toComplex‖ + 20 * ‖a5.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn2.1, hn3.1, hn4.1, hn5.1]) (le_of_lt hS_pos)
  | [a0, a1, a2, a3, a4, a5, a6] =>
    have hevg := evalPolyDerivs_len7 a0 a1 a2 a3 a4 a5 a6 pt.a pt.b pt.c (ne_of_gt hc)
    have hK_eq : (((S : ℝ) * (cd : ℝ) : ℝ) : ℂ) = (S : ℂ) * ((pt.c : ℝ) : ℂ) ^ 6 := by
      rw [← hcd_eq, hevg.1]; push_cast; ring
    refine ⟨fun z => by simp [getC, polyEvalC_len7],
      by rw [hK_eq, polyEvalC_len7]; simpa [PythPt.toUnit] using hevg.2.1,
      by rw [hK_eq]; simpa [getC, PythPt.toUnit] using hevg.2.2.1, ?_⟩
    simp only [computeL2, Bool.and_eq_true] at hL2 ⊢
    have hn2 := normUpperChecked_sound hL2.1.1.1.1 rfl
    have hn3 := normUpperChecked_sound hL2.1.1.1.2 rfl
    have hn4 := normUpperChecked_sound hL2.1.1.2 rfl
    have hn5 := normUpperChecked_sound hL2.1.2 rfl
    have hn6 := normUpperChecked_sound hL2.2 rfl
    simp only [getC, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, norm_toScaled]
    push_cast
    have hdiv : 2 * (‖a2.toComplex‖ / (S : ℝ)) + 6 * (‖a3.toComplex‖ / (S : ℝ)) +
        12 * (‖a4.toComplex‖ / (S : ℝ)) + 20 * (‖a5.toComplex‖ / (S : ℝ)) + 30 * (‖a6.toComplex‖ / (S : ℝ)) =
        (2 * ‖a2.toComplex‖ + 6 * ‖a3.toComplex‖ + 12 * ‖a4.toComplex‖ + 20 * ‖a5.toComplex‖ + 30 * ‖a6.toComplex‖) / (S : ℝ) := by ring
    rw [hdiv]; exact div_le_div_of_nonneg_right (by linarith [hn2.1, hn3.1, hn4.1, hn5.1, hn6.1]) (le_of_lt hS_pos)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hlen

/-- Standalone soundness lemma for `checkPerturbPt` (keeps proof context small & fast!). -/
private lemma checkPerturbPt_sound
    {p0 : GInt} {r cd : Int} {g_cc : List GInt} {hx hy r_ub : Int} {pt : PythPt}
    {dmode : Bool} {u dw : ℂ}
    (hr_pos : 0 < r) (hr_ge : ‖p0.toComplex‖ ≤ (r : ℝ)) (hcd_pos : 0 < cd)
    (hpt_c : 0 < pt.c) (hpt_du : 0 ≤ pt.du) (hpt_u_norm : ‖pt.toUnit‖ = 1)
    (hu : ‖u‖ = 1) (hpt_dist : ‖u - pt.toUnit‖ ≤ (pt.du : ℝ) / (S : ℝ))
    (hlen : g_cc.isEmpty = false → (g_cc.length = 5 ∨ g_cc.length = 6 ∨ g_cc.length = 7) ∧
      (evalPolyDerivs g_cc pt.a pt.b pt.c).2.2.2 = cd)
    (hL2_ok : (computeL2 g_cc).1 = true)
    (hre_b : dmode = false → |dw.re| ≤ (hx : ℝ) / (S : ℝ))
    (him_b : dmode = false → |dw.im| ≤ (hy : ℝ) / (S : ℝ))
    (hn_b : ‖dw‖ ≤ (r_ub : ℝ) / (S : ℝ))
    (hr_nn : 0 ≤ r_ub)
    (hres_ok : (checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode).1 = true) :
    0 ≤ ((checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode).2.1 : ℝ) +
        ((checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode).2.2 : ℝ) ∧
    -(((checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode).2.1 : ℝ) +
      ((checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode).2.2 : ℝ)) / ((S : ℝ) * (cd : ℝ)) ≤
      ((starRingEnd ℂ p0.toComplex / ((r : ℝ) : ℂ)) * (polyEvalC g_cc u * dw)).re := by
  set res := checkPerturbPt p0.conj r cd g_cc (computeL2 g_cc).2 hx hy r_ub pt dmode
  set dir : ℂ := starRingEnd ℂ p0.toComplex / ((r : ℝ) : ℂ)
  set K : ℝ := (S : ℝ) * (cd : ℝ)
  have hS_pos := S_pos_R
  have hS_posI := S_pos_I
  have hr_posR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr_pos
  have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hr_pos)
  have hcd_posR : (0 : ℝ) < (cd : ℝ) := Int.cast_pos.mpr hcd_pos
  have hK_pos : 0 < K := mul_pos hS_pos hcd_posR
  have hdu_nnR : (0 : ℝ) ≤ (pt.du : ℝ) / (S : ℝ) := div_nonneg (int_cast_nonneg hpt_du) (le_of_lt hS_pos)
  have hdir_norm : ‖dir‖ ≤ 1 := by
    dsimp only [dir]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_posR)]
    exact (div_le_one hr_posR).mpr hr_ge
  cases g_cc with
  | nil =>
    simp only [res, checkPerturbPt, List.isEmpty_nil, ↓reduceIte, polyEvalC, zero_mul, mul_zero,
      Complex.zero_re, Int.cast_zero, add_zero, neg_zero, zero_div, le_refl, and_self]
  | cons g0_c grest =>
    set g_cc : List GInt := g0_c :: grest
    have hnot_emp : g_cc.isEmpty = false := rfl
    rcases hlen hnot_emp with ⟨hgl, hgcd⟩
    rcases evalPolyDerivs_padded_L2 g_cc pt cd hgl hgcd hL2_ok hpt_c with ⟨hg_eq, hg0_eq, hgd1_eq, hL2_le⟩
    set evg := evalPolyDerivs g_cc pt.a pt.b pt.c
    set dR : ℝ := (pt.du : ℝ) / (S : ℝ)
    have hL2_nn : (0 : ℝ) ≤ ((computeL2 g_cc).2 : ℝ) := by
      have hnn : (0 : ℝ) ≤ 2 * ‖(getC g_cc 2).toScaled‖ + 6 * ‖(getC g_cc 3).toScaled‖ +
          12 * ‖(getC g_cc 4).toScaled‖ + 20 * ‖(getC g_cc 5).toScaled‖ + 30 * ‖(getC g_cc 6).toScaled‖ := by positivity
      have hdiv := hnn.trans hL2_le
      rw [le_div_iff₀ hS_pos] at hdiv; linarith
    have harc_g := poly6_arc_deriv_bound
      (getC g_cc 0).toScaled (getC g_cc 1).toScaled (getC g_cc 2).toScaled (getC g_cc 3).toScaled
      (getC g_cc 4).toScaled (getC g_cc 5).toScaled (getC g_cc 6).toScaled
      pt.toUnit u hpt_u_norm hu hpt_dist hdu_nnR
    rw [← hg_eq u, ← hg_eq pt.toUnit] at harc_g
    have hok_gd1 : (normUpperChecked evg.2.1).1 = true := by
      dsimp only [res, checkPerturbPt] at hres_ok
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hres_ok
      cases dmode
      · simpa using hres_ok
      · simp only [↓reduceIte, Bool.and_eq_true] at hres_ok; exact hres_ok.1
    have hngd1 := normUpperChecked_sound hok_gd1 rfl
    have hgd1_norm : ‖(getC g_cc 1).toScaled + 2 * (getC g_cc 2).toScaled * pt.toUnit +
        3 * (getC g_cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC g_cc 4).toScaled * pt.toUnit ^ 3 +
        5 * (getC g_cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC g_cc 6).toScaled * pt.toUnit ^ 5‖ ≤
        ((normUpperChecked evg.2.1).2 : ℝ) / K := by
      have h1 := congrArg norm hgd1_eq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hpt_u_norm, one_mul] at h1
      rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact hngd1.1
    set ec_int : Int := cdiv ((normUpperChecked evg.2.1).2 * r_ub * pt.du) (S * S) +
        cdiv ((computeL2 g_cc).2 * cd * r_ub * (pt.du * pt.du)) (2 * (S * S * S))
    have hr_ub_nnR : (0 : ℝ) ≤ (r_ub : ℝ) := int_cast_nonneg hr_nn
    have hdu_nnI : (0 : ℝ) ≤ (pt.du : ℝ) := int_cast_nonneg hpt_du
    have hec_nn : (0 : ℝ) ≤ (ec_int : ℝ) := by
      have h1 := cdiv_ge_div (a := (normUpperChecked evg.2.1).2 * r_ub * pt.du) (by positivity : (0 : Int) < S * S)
      have h2 := cdiv_ge_div (a := (computeL2 g_cc).2 * cd * r_ub * (pt.du * pt.du)) (by positivity : (0 : Int) < 2 * (S * S * S))
      have hnn1 : 0 ≤ (((normUpperChecked evg.2.1).2 * r_ub * pt.du : Int) : ℝ) / ((S * S : Int) : ℝ) := by
        push_cast; have := hngd1.2; positivity
      have hnn2 : 0 ≤ (((computeL2 g_cc).2 * cd * r_ub * (pt.du * pt.du) : Int) : ℝ) / ((2 * (S * S * S) : Int) : ℝ) := by
        push_cast; positivity
      dsimp only [ec_int]; push_cast; linarith
    have hec_bound : ‖polyEvalC g_cc u - polyEvalC g_cc pt.toUnit‖ * ‖dw‖ ≤ (ec_int : ℝ) / K := by
      have h1 : ‖polyEvalC g_cc u - polyEvalC g_cc pt.toUnit‖ ≤
          (((normUpperChecked evg.2.1).2 : ℝ) / K) * dR + (((computeL2 g_cc).2 : ℝ) / (S : ℝ) / 2) * dR ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right hgd1_norm hdu_nnR
        have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL2_le (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg dR)
        linarith
      have hprod := mul_le_mul h1 hn_b (norm_nonneg dw) (by have := hngd1.2; positivity)
      have hcdv1 := cdiv_ge_div (a := (normUpperChecked evg.2.1).2 * r_ub * pt.du) (by positivity : (0 : Int) < S * S)
      have hcdv2 := cdiv_ge_div (a := (computeL2 g_cc).2 * cd * r_ub * (pt.du * pt.du)) (by positivity : (0 : Int) < 2 * (S * S * S))
      have hRHS : ((((normUpperChecked evg.2.1).2 : ℝ) / K) * dR + (((computeL2 g_cc).2 : ℝ) / (S : ℝ) / 2) * dR ^ 2) *
          ((r_ub : ℝ) / (S : ℝ)) =
          ((((normUpperChecked evg.2.1).2 * r_ub * pt.du : Int) : ℝ) / ((S * S : Int) : ℝ) +
           (((computeL2 g_cc).2 * cd * r_ub * (pt.du * pt.du) : Int) : ℝ) / ((2 * (S * S * S) : Int) : ℝ)) / K := by
        dsimp only [dR, K]; push_cast; field_simp [ne_of_gt hS_pos, ne_of_gt hcd_posR]
      dsimp only [ec_int]; push_cast
      exact hprod.trans (by rw [hRHS]; exact div_le_div_of_nonneg_right (add_le_add hcdv1 hcdv2) (le_of_lt hK_pos))
    have hsplit_g : (dir * (polyEvalC g_cc u * dw)).re =
        (dir * (polyEvalC g_cc pt.toUnit * dw)).re +
        (dir * ((polyEvalC g_cc u - polyEvalC g_cc pt.toUnit) * dw)).re := by
      have : dir * (polyEvalC g_cc u * dw) = dir * (polyEvalC g_cc pt.toUnit * dw) +
          dir * ((polyEvalC g_cc u - polyEvalC g_cc pt.toUnit) * dw) := by ring
      rw [this, Complex.add_re]
    have hcross_re : -((ec_int : ℝ) / K) ≤ (dir * ((polyEvalC g_cc u - polyEvalC g_cc pt.toUnit) * dw)).re := by
      have hbn : ‖dir * ((polyEvalC g_cc u - polyEvalC g_cc pt.toUnit) * dw)‖ ≤ (ec_int : ℝ) / K := by
        rw [norm_mul, norm_mul]
        calc ‖dir‖ * (‖polyEvalC g_cc u - polyEvalC g_cc pt.toUnit‖ * ‖dw‖)
            ≤ 1 * (‖polyEvalC g_cc u - polyEvalC g_cc pt.toUnit‖ * ‖dw‖) :=
              mul_le_mul_of_nonneg_right hdir_norm (by positivity)
          _ = ‖polyEvalC g_cc u - polyEvalC g_cc pt.toUnit‖ * ‖dw‖ := one_mul _
          _ ≤ (ec_int : ℝ) / K := hec_bound
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hbn)).1]
    cases dmode
    · -- Box directional mode (`dmode = false`)
      have hre_le := hre_b rfl; have him_le := him_b rfl
      set q := GInt.mul p0.conj evg.1
      set eb_int : Int := cdiv (Int.ofNat q.re.natAbs * hx + Int.ofNat q.im.natAbs * hy) (r * S)
      have hq_eq : q.toComplex = (((r : ℝ) * K : ℝ) : ℂ) * (dir * polyEvalC g_cc pt.toUnit) := by
        dsimp only [q]; rw [GInt.toComplex_mul, GInt.toComplex_conj, hg0_eq]; dsimp only [dir]; push_cast
        field_simp [hrC]; dsimp only [K]; push_cast; ring
      have hqre : (q.re : ℝ) = ((r : ℝ) * K) * (dir * polyEvalC g_cc pt.toUnit).re := by
        have := congrArg Complex.re hq_eq
        simpa [GInt.toComplex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
      have hqim : (q.im : ℝ) = ((r : ℝ) * K) * (dir * polyEvalC g_cc pt.toUnit).im := by
        have := congrArg Complex.im hq_eq
        simpa [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
      have hcdv := cdiv_ge_div (a := Int.ofNat q.re.natAbs * hx + Int.ofNat q.im.natAbs * hy) (mul_pos hr_pos hS_posI)
      have hqre_abs : |(dir * polyEvalC g_cc pt.toUnit).re| = (q.re.natAbs : ℝ) / ((r : ℝ) * K) := by
        have ha : |(q.re : ℝ)| = ((r : ℝ) * K) * |(dir * polyEvalC g_cc pt.toUnit).re| := by
          rw [hqre, abs_mul, abs_of_pos (mul_pos hr_posR hK_pos)]
        have hb : |(q.re : ℝ)| = (q.re.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [eq_div_iff (ne_of_gt (mul_pos hr_posR hK_pos)), mul_comm]; linarith
      have hqim_abs : |(dir * polyEvalC g_cc pt.toUnit).im| = (q.im.natAbs : ℝ) / ((r : ℝ) * K) := by
        have ha : |(q.im : ℝ)| = ((r : ℝ) * K) * |(dir * polyEvalC g_cc pt.toUnit).im| := by
          rw [hqim, abs_mul, abs_of_pos (mul_pos hr_posR hK_pos)]
        have hb : |(q.im : ℝ)| = (q.im.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [eq_div_iff (ne_of_gt (mul_pos hr_posR hK_pos)), mul_comm]; linarith
      have hbox_re : -((eb_int : ℝ) / K) ≤ (dir * (polyEvalC g_cc pt.toUnit * dw)).re := by
        have hmul_eq : (dir * (polyEvalC g_cc pt.toUnit * dw)).re =
            (dir * polyEvalC g_cc pt.toUnit).re * dw.re - (dir * polyEvalC g_cc pt.toUnit).im * dw.im := by
          rw [← mul_assoc, Complex.mul_re]
        have habs_re : |(dir * polyEvalC g_cc pt.toUnit).re * dw.re| ≤
            ((Int.ofNat q.re.natAbs * hx : Int) : ℝ) / (((r * S : Int) : ℝ) * K) := by
          rw [abs_mul, hqre_abs]
          have hnn : (0 : ℝ) ≤ (q.re.natAbs : ℝ) / ((r : ℝ) * K) := by positivity
          calc _ ≤ ((q.re.natAbs : ℝ) / ((r : ℝ) * K)) * ((hx : ℝ) / (S : ℝ)) :=
                mul_le_mul_of_nonneg_left hre_le hnn
            _ = _ := by
                have hqra : ((Int.ofNat q.re.natAbs : Int) : ℝ) = (q.re.natAbs : ℝ) := rfl
                rw [Int.cast_mul, Int.cast_mul, hqra]; ring
        have habs_im : |(dir * polyEvalC g_cc pt.toUnit).im * dw.im| ≤
            ((Int.ofNat q.im.natAbs * hy : Int) : ℝ) / (((r * S : Int) : ℝ) * K) := by
          rw [abs_mul, hqim_abs]
          have hnn : (0 : ℝ) ≤ (q.im.natAbs : ℝ) / ((r : ℝ) * K) := by positivity
          calc _ ≤ ((q.im.natAbs : ℝ) / ((r : ℝ) * K)) * ((hy : ℝ) / (S : ℝ)) :=
                mul_le_mul_of_nonneg_left him_le hnn
            _ = _ := by
                have hqia : ((Int.ofNat q.im.natAbs : Int) : ℝ) = (q.im.natAbs : ℝ) := rfl
                rw [Int.cast_mul, Int.cast_mul, hqia]; ring
        have hsum_le : ((Int.ofNat q.re.natAbs * hx : Int) : ℝ) / (((r * S : Int) : ℝ) * K) +
            ((Int.ofNat q.im.natAbs * hy : Int) : ℝ) / (((r * S : Int) : ℝ) * K) ≤ (eb_int : ℝ) / K := by
          have : ((Int.ofNat q.re.natAbs * hx : Int) : ℝ) / (((r * S : Int) : ℝ) * K) +
              ((Int.ofNat q.im.natAbs * hy : Int) : ℝ) / (((r * S : Int) : ℝ) * K) =
              (((Int.ofNat q.re.natAbs * hx + Int.ofNat q.im.natAbs * hy : Int) : ℝ) / ((r * S : Int) : ℝ)) / K := by
            push_cast; ring
          rw [this]; exact div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
        rw [hmul_eq]
        linarith [(abs_le.mp habs_re).1, (abs_le.mp habs_im).2, hsum_le]
      have heb_nn : (0 : ℝ) ≤ (eb_int : ℝ) := by
        have hx_nn : (0 : ℝ) ≤ (hx : ℝ) := by
          have h := (abs_nonneg dw.re).trans hre_le; rw [le_div_iff₀ hS_pos] at h; linarith
        have hy_nn : (0 : ℝ) ≤ (hy : ℝ) := by
          have h := (abs_nonneg dw.im).trans him_le; rw [le_div_iff₀ hS_pos] at h; linarith
        have hnn : 0 ≤ ((Int.ofNat q.re.natAbs * hx + Int.ofNat q.im.natAbs * hy : Int) : ℝ) / ((r * S : Int) : ℝ) := by
          simp only [Int.ofNat_eq_natCast]; push_cast; positivity
        linarith
      have hres_eq : res.2.1 = eb_int ∧ res.2.2 = ec_int := ⟨rfl, rfl⟩
      rw [hres_eq.1, hres_eq.2, hsplit_g]
      exact ⟨by linarith, by rw [neg_div, add_div]; linarith⟩
    · -- Disk mode (`dmode = true`)
      have hok_g0 : (normUpperChecked evg.1).1 = true := by
        dsimp only [res, checkPerturbPt] at hres_ok
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hres_ok
        exact hres_ok.2
      have hng0 := normUpperChecked_sound hok_g0 rfl
      set eb_int : Int := cdiv ((normUpperChecked evg.1).2 * r_ub) S
      have hg0_norm : ‖polyEvalC g_cc pt.toUnit‖ ≤ ((normUpperChecked evg.1).2 : ℝ) / K := by
        have h1 := congrArg norm hg0_eq
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos)] at h1
        rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact hng0.1
      have hcdv := cdiv_ge_div (a := (normUpperChecked evg.1).2 * r_ub) hS_posI
      have hbox_re : -((eb_int : ℝ) / K) ≤ (dir * (polyEvalC g_cc pt.toUnit * dw)).re := by
        have hbn : ‖dir * (polyEvalC g_cc pt.toUnit * dw)‖ ≤ (eb_int : ℝ) / K := by
          rw [norm_mul, norm_mul]
          calc ‖dir‖ * (‖polyEvalC g_cc pt.toUnit‖ * ‖dw‖)
              ≤ 1 * ((((normUpperChecked evg.1).2 : ℝ) / K) * ((r_ub : ℝ) / (S : ℝ))) :=
                mul_le_mul hdir_norm (mul_le_mul hg0_norm hn_b (norm_nonneg dw) (by have := hng0.2; positivity))
                  (by positivity) (by norm_num)
            _ = ((((normUpperChecked evg.1).2 * r_ub : Int) : ℝ) / (S : ℝ)) / K := by push_cast; ring
            _ ≤ (eb_int : ℝ) / K := div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
        linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hbn)).1]
      have heb_nn : (0 : ℝ) ≤ (eb_int : ℝ) := by
        have hnn : 0 ≤ (((normUpperChecked evg.1).2 * r_ub : Int) : ℝ) / (S : ℝ) := by
          push_cast; have := hng0.2; positivity
        linarith
      have hres_eq : res.2.1 = eb_int ∧ res.2.2 = ec_int := ⟨rfl, rfl⟩
      rw [hres_eq.1, hres_eq.2, hsplit_g]
      exact ⟨by linarith, by rw [neg_div, add_div]; linarith⟩

set_option maxHeartbeats 600000 in
/-- Core point-wise helper: if `checkPolyCircle` passes, then on any `u` with `‖u‖ = 1`
    (outside the skipped `‖u - 1‖ ≤ 1/4` region when `skipNear1 = true`), we have the
    exact strict lower bound `((target + 1 : Int) : ℝ) / S ≤ ‖(1 - t) * P(u) + t * F(u)‖`! -/
theorem checkPolyCircle_bdy_sound
    {cc d2_cc d3_cc : List GInt}
    {hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Int}
    {grid : List PythPt} {skipNear1 diskMode2 : Bool}
    (hgrid : ValidUnitGrid grid)
    (hcheck : checkPolyCircle cc d2_cc d3_cc hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target grid skipNear1 diskMode2 = true)
    (dw2 dw3 : ℂ)
    (hdw2_re : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (S : ℝ))
    (hdw2_im : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (S : ℝ))
    (hdw2_n : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ))
    (hdw3_re : |dw3.re| ≤ (hx3 : ℝ) / (S : ℝ))
    (hdw3_im : |dw3.im| ≤ (hy3 : ℝ) / (S : ℝ))
    (hdw3_n : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (F : ℂ → ℂ)
    (hF_approx : ∀ u : ℂ, ‖u‖ = 1 → (skipNear1 = true → (1 / 4 : ℝ) < ‖u - 1‖) →
      ‖F u - (polyEvalC cc u + polyEvalC d2_cc u * dw2 + polyEvalC d3_cc u * dw3)‖ ≤
        (rem_unif : ℝ) / (S : ℝ)) :
    ∀ u : ℂ, ‖u‖ = 1 → (skipNear1 = true → (1 / 4 : ℝ) < ‖u - 1‖) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((target + 1 : Int) : ℝ) / (S : ℝ) ≤
          ‖((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u‖ := by
  unfold checkPolyCircle at hcheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhx2_nn, hhy2_nn⟩, hr2_nnI⟩, hhx3_nn⟩, hhy3_nn⟩, hr3_nnI⟩,
    hrem_nnI⟩, htarget_nnI⟩, hlen2⟩, hlen3⟩, hsc_true⟩, hL3_ok⟩, hL2_2_ok⟩, hL2_3_ok⟩, hgrid_all⟩
  have hS_pos := S_pos_R
  have hS_posI := S_pos_I
  have hrem_nn : (0 : ℝ) ≤ (rem_unif : ℝ) := int_cast_nonneg hrem_nnI
  intro u hu hskip t ht
  rcases hgrid.2 u hu with ⟨pt, hpt_mem, hpt_dist⟩
  rcases hgrid.1 pt hpt_mem with ⟨hpt_c, hpt_du, hpt_pyth⟩
  have hpt_ok := List.all_eq_true.mp hgrid_all pt hpt_mem
  unfold checkPolyCirclePt at hpt_ok
  have hnot_skip : (if skipNear1 then
      let (ok_u1, n_u1) := normUpperChecked ⟨pt.a - pt.c, pt.b⟩
      ok_u1 && 4 * (n_u1 * S + pt.du * pt.c) <= S * pt.c
    else false) = false := by
    cases hsn : skipNear1
    · rfl
    · simp only [↓reduceIte]
      by_contra htr
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at htr
      have hnu := normUpperChecked_sound htr.1 rfl
      have hcR : (0 : ℝ) < (pt.c : ℝ) := Int.cast_pos.mpr hpt_c
      have hu1_le : ‖pt.toUnit - 1‖ ≤ ((normUpper (pt.a - pt.c) pt.b : ℝ)) / (pt.c : ℝ) := by
        have hsub : pt.toUnit - 1 = (⟨pt.a - pt.c, pt.b⟩ : GInt).toComplex / ((pt.c : ℝ) : ℂ) := by
          unfold PythPt.toUnit GInt.toComplex
          have hcC : ((pt.c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcR)
          field_simp [hcC]; push_cast; ring
        rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcR)]
        exact div_le_div_of_nonneg_right hnu.1 (le_of_lt hcR)
      have htri : ‖u - 1‖ ≤ ‖u - pt.toUnit‖ + ‖pt.toUnit - 1‖ := by
        have : u - 1 = (u - pt.toUnit) + (pt.toUnit - 1) := by ring
        rw [this]; exact norm_add_le _ _
      have hle4 : 4 * ‖u - 1‖ ≤ 1 := by
        have hineq : ((4 * (normUpper (pt.a - pt.c) pt.b * S + pt.du * pt.c) : Int) : ℝ) ≤
            ((S * pt.c : Int) : ℝ) := Int.cast_le.mpr htr.2
        push_cast at hineq
        have hcomb : 4 * ((pt.du : ℝ) / (S : ℝ) + (normUpper (pt.a - pt.c) pt.b : ℝ) / (pt.c : ℝ)) ≤ 1 := by
          have : 4 * ((pt.du : ℝ) / (S : ℝ) + (normUpper (pt.a - pt.c) pt.b : ℝ) / (pt.c : ℝ)) =
              (4 * ((normUpper (pt.a - pt.c) pt.b : ℝ) * (S : ℝ) + (pt.du : ℝ) * (pt.c : ℝ))) /
              ((S : ℝ) * (pt.c : ℝ)) := by field_simp [ne_of_gt hS_pos, ne_of_gt hcR]; ring
          rw [this, div_le_one (mul_pos hS_pos hcR)]; linarith
        linarith
      linarith [hskip hsn]
  have hpt_not_c : ¬(pt.c ≤ 0 ∨ pt.du < 0) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hpt_not_c, ↓reduceIte, hnot_skip, Bool.false_eq_true] at hpt_ok
  have hpt_u_norm : ‖pt.toUnit‖ = 1 := PythPt.norm_toUnit hpt_c hpt_pyth
  have hdu_nnR : (0 : ℝ) ≤ (pt.du : ℝ) / (S : ℝ) := div_nonneg (int_cast_nonneg hpt_du) (le_of_lt hS_pos)
  set ev := evalPolyDerivs cc pt.a pt.b pt.c
  set p0 := ev.1; set ud1 := ev.2.1; set u2d2 := ev.2.2.1; set cd := ev.2.2.2
  set r := isqrtUpper p0.re p0.im
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpt_ok
  rcases hpt_ok with ⟨⟨⟨⟨⟨⟨⟨hr_pos, hr_sq⟩, hcd_pos⟩, hok_d1⟩, hok_d2⟩, hok2⟩, hok3⟩, hlb_int⟩
  have hr_posR : (0 : ℝ) < (r : ℝ) := Int.cast_pos.mpr hr_pos
  have hcd_posR : (0 : ℝ) < (cd : ℝ) := Int.cast_pos.mpr hcd_pos
  have hr_ge_norm : ‖p0.toComplex‖ ≤ (r : ℝ) := by
    have hsq : ‖p0.toComplex‖ ^ 2 ≤ (r : ℝ) ^ 2 := by rw [← GInt.normSq_toReal, sq]; exact_mod_cast hr_sq
    nlinarith [norm_nonneg p0.toComplex]
  set dir : ℂ := starRingEnd ℂ p0.toComplex / ((r : ℝ) : ℂ)
  have hdir_norm : ‖dir‖ ≤ 1 := by
    dsimp only [dir]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_posR)]
    exact (div_le_one hr_posR).mpr hr_ge_norm
  set K : ℝ := (S : ℝ) * (cd : ℝ)
  have hK_pos : 0 < K := mul_pos hS_pos hcd_posR
  rcases evalPolyDerivs_padded_L3 cc pt hsc_true hL3_ok hpt_c with ⟨hP_eq, hp0_eq, hud1_eq, hu2d2_eq, hL3_le⟩
  have htan := poly6_arc_tangent_lower_bound
    (getC cc 0).toScaled (getC cc 1).toScaled (getC cc 2).toScaled (getC cc 3).toScaled
    (getC cc 4).toScaled (getC cc 5).toScaled (getC cc 6).toScaled
    dir pt.toUnit u hpt_u_norm hu hdir_norm hpt_dist hdu_nnR
  rw [← hP_eq u] at htan
  set dR : ℝ := (pt.du : ℝ) / (S : ℝ)
  have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hr_pos)
  have hK_ne : ((K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hK_pos)
  have hP0_re : ((p0.normSq / r : Int) : ℝ) / K ≤ (dir * (
      (getC cc 0).toScaled + (getC cc 1).toScaled * pt.toUnit + (getC cc 2).toScaled * pt.toUnit ^ 2 +
      (getC cc 3).toScaled * pt.toUnit ^ 3 + (getC cc 4).toScaled * pt.toUnit ^ 4 +
      (getC cc 5).toScaled * pt.toUnit ^ 5 + (getC cc 6).toScaled * pt.toUnit ^ 6)).re := by
    have heq : dir * ((getC cc 0).toScaled + (getC cc 1).toScaled * pt.toUnit +
        (getC cc 2).toScaled * pt.toUnit ^ 2 + (getC cc 3).toScaled * pt.toUnit ^ 3 +
        (getC cc 4).toScaled * pt.toUnit ^ 4 + (getC cc 5).toScaled * pt.toUnit ^ 5 +
        (getC cc 6).toScaled * pt.toUnit ^ 6) =
        (starRingEnd ℂ p0.toComplex * p0.toComplex) / (((r : ℝ) * K : ℝ) : ℂ) := by
      have hP0_div : ((getC cc 0).toScaled + (getC cc 1).toScaled * pt.toUnit +
          (getC cc 2).toScaled * pt.toUnit ^ 2 + (getC cc 3).toScaled * pt.toUnit ^ 3 +
          (getC cc 4).toScaled * pt.toUnit ^ 4 + (getC cc 5).toScaled * pt.toUnit ^ 5 +
          (getC cc 6).toScaled * pt.toUnit ^ 6) = p0.toComplex / ((K : ℝ) : ℂ) := by
        rw [hp0_eq, mul_div_cancel_left₀ _ hK_ne]
      dsimp only [dir]; rw [hP0_div, div_mul_div_comm]; dsimp only [K]; push_cast; ring
    rw [heq, Complex.conj_mul']
    have hnorm : ((‖p0.toComplex‖ : ℂ) ^ 2) = (((p0.normSq : Int) : ℝ) : ℂ) := by
      rw [GInt.normSq_toReal]; push_cast; rfl
    rw [hnorm]
    simp only [Complex.div_ofReal_re, Complex.ofReal_re]
    have hed := ediv_le_div (a := p0.normSq) hr_pos
    calc ((p0.normSq / r : Int) : ℝ) / K ≤ ((p0.normSq : ℝ) / (r : ℝ)) / K :=
          div_le_div_of_nonneg_right hed (le_of_lt hK_pos)
      _ = (p0.normSq : ℝ) / ((r : ℝ) * K) := by ring
  have hz1_eq : (GInt.mul p0.conj ud1).toComplex = (((r : ℝ) * K : ℝ) : ℂ) *
      (dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
        3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
        5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)) := by
    rw [GInt.toComplex_mul, GInt.toComplex_conj, hud1_eq]; dsimp only [dir]; push_cast
    field_simp [hrC]; dsimp only [K]; push_cast; ring
  have hz2_eq : (GInt.mul p0.conj u2d2).toComplex = (((r : ℝ) * K : ℝ) : ℂ) *
      (dir * pt.toUnit ^ 2 * (2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
        12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
        30 * (getC cc 6).toScaled * pt.toUnit ^ 4)) := by
    rw [GInt.toComplex_mul, GInt.toComplex_conj, hu2d2_eq]; dsimp only [dir]; push_cast
    field_simp [hrC]; dsimp only [K]; push_cast; ring
  have he1_bound :
      |(dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
        3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
        5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).im| * dR ≤
      (cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) : ℝ) / K := by
    have him : ((GInt.mul p0.conj ud1).im : ℝ) = ((r : ℝ) * K) *
        (dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
          3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
          5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).im := by
      have := congrArg Complex.im hz1_eq
      simpa [GInt.toComplex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
    have habs_im : |(dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
        3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
        5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).im| =
        ((Int.ofNat (GInt.mul p0.conj ud1).im.natAbs : Int) : ℝ) / ((r : ℝ) * K) := by
      have h1 : |((GInt.mul p0.conj ud1).im : ℝ)| = ((r : ℝ) * K) *
          |(dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
            3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
            5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).im| := by
        rw [him, abs_mul, abs_of_pos (mul_pos hr_posR hK_pos)]
      have h2 : |((GInt.mul p0.conj ud1).im : ℝ)| = ((Int.ofNat (GInt.mul p0.conj ud1).im.natAbs : Int) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.ofNat_eq_natCast]
      rw [eq_div_iff (ne_of_gt (mul_pos hr_posR hK_pos)), mul_comm]; linarith
    have hcdv := cdiv_ge_div (a := Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (mul_pos hr_pos hS_posI)
    rw [habs_im]
    calc (((Int.ofNat (GInt.mul p0.conj ud1).im.natAbs : Int) : ℝ) / ((r : ℝ) * K)) * dR
        = (((Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du : Int) : ℝ) / ((r * S : Int) : ℝ)) / K := by
          dsimp only [dR]; push_cast; ring
      _ ≤ (cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) : ℝ) / K :=
          div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
  have he2_bound :
      max 0 ((dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
        3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
        5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).re +
        (dir * pt.toUnit ^ 2 * (2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
        12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
        30 * (getC cc 6).toScaled * pt.toUnit ^ 4)).re) * (dR ^ 2 / 2) ≤
      (cdiv ((if (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
              then (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re else 0) * pt.du * pt.du)
            (2 * r * S * S) : ℝ) / K := by
    have hre_sum : (((GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re : Int) : ℝ) = ((r : ℝ) * K) *
        ((dir * pt.toUnit * ((getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
          3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
          5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).re +
         (dir * pt.toUnit ^ 2 * (2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
          12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
          30 * (getC cc 6).toScaled * pt.toUnit ^ 4)).re) := by
      have h1 := congrArg Complex.re hz1_eq
      have h2 := congrArg Complex.re hz2_eq
      simp only [GInt.toComplex_re, Complex.re_ofReal_mul] at h1 h2
      rw [Int.cast_add, h1, h2]; ring
    set s12 : Int := (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re
    set t2_int : Int := if s12 > 0 then s12 else 0
    have ht2_eq : max 0 ((dir * pt.toUnit * ((getC cc 1).toScaled +
        2 * (getC cc 2).toScaled * pt.toUnit + 3 * (getC cc 3).toScaled * pt.toUnit ^ 2 +
        4 * (getC cc 4).toScaled * pt.toUnit ^ 3 + 5 * (getC cc 5).toScaled * pt.toUnit ^ 4 +
        6 * (getC cc 6).toScaled * pt.toUnit ^ 5)).re +
        (dir * pt.toUnit ^ 2 * (2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
        12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
        30 * (getC cc 6).toScaled * pt.toUnit ^ 4)).re) = (t2_int : ℝ) / ((r : ℝ) * K) := by
      rw [eq_div_iff (ne_of_gt (mul_pos hr_posR hK_pos)), mul_comm,
          mul_max_of_nonneg _ _ (le_of_lt (mul_pos hr_posR hK_pos)), mul_zero, ← hre_sum]
      dsimp only [t2_int, s12]
      by_cases hgt : (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
      · rw [if_pos hgt, max_eq_right (by exact_mod_cast le_of_lt hgt)]
      · rw [if_neg hgt, Int.cast_zero, max_eq_left (by exact_mod_cast (by omega : (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re ≤ 0))]
    have hcdv := cdiv_ge_div (a := t2_int * pt.du * pt.du) (by positivity : (0 : Int) < 2 * r * S * S)
    rw [ht2_eq]
    calc ((t2_int : ℝ) / ((r : ℝ) * K)) * (dR ^ 2 / 2)
        = (((t2_int * pt.du * pt.du : Int) : ℝ) / ((2 * r * S * S : Int) : ℝ)) / K := by
          dsimp only [dR]; push_cast; ring
      _ ≤ (cdiv (t2_int * pt.du * pt.du) (2 * r * S * S) : ℝ) / K :=
          div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
  have hnd1 := normUpperChecked_sound hok_d1 rfl
  have hnd2 := normUpperChecked_sound hok_d2 rfl
  have hd1_norm : ‖(getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
      3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
      5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5‖ ≤
      ((normUpperChecked ud1).2 : ℝ) / K := by
    have h1 := congrArg norm hud1_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, hpt_u_norm, one_mul] at h1
    rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact hnd1.1
  have hd2_norm : ‖2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
      12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
      30 * (getC cc 6).toScaled * pt.toUnit ^ 4‖ ≤ ((normUpperChecked u2d2).2 : ℝ) / K := by
    have h1 := congrArg norm hu2d2_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hK_pos), norm_mul, norm_pow,
        hpt_u_norm, one_pow, one_mul] at h1
    rw [le_div_iff₀ hK_pos, mul_comm, ← h1]; exact hnd2.1
  have he3_bound : ‖(getC cc 1).toScaled + 2 * (getC cc 2).toScaled * pt.toUnit +
      3 * (getC cc 3).toScaled * pt.toUnit ^ 2 + 4 * (getC cc 4).toScaled * pt.toUnit ^ 3 +
      5 * (getC cc 5).toScaled * pt.toUnit ^ 4 + 6 * (getC cc 6).toScaled * pt.toUnit ^ 5‖ * (dR ^ 4 / 8) ≤
      (cdiv ((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : ℝ) / K := by
    have hcdv := cdiv_ge_div (a := (normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du)))
      (by positivity : (0 : Int) < 8 * (S * S * (S * S)))
    calc _ ≤ (((normUpperChecked ud1).2 : ℝ) / K) * (dR ^ 4 / 8) :=
          mul_le_mul_of_nonneg_right hd1_norm (by positivity)
      _ = ((((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du)) : Int) : ℝ) /
           ((8 * (S * S * (S * S)) : Int) : ℝ)) / K := by dsimp only [dR]; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
  have he4_bound : ‖2 * (getC cc 2).toScaled + 6 * (getC cc 3).toScaled * pt.toUnit +
      12 * (getC cc 4).toScaled * pt.toUnit ^ 2 + 20 * (getC cc 5).toScaled * pt.toUnit ^ 3 +
      30 * (getC cc 6).toScaled * pt.toUnit ^ 4‖ * (dR ^ 3 / 2 + dR ^ 4 / 8) ≤
      ((cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du)) (2 * (S * S * S)) +
        cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : Int) : ℝ) / K := by
    have hcdv1 := cdiv_ge_div (a := (normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du))
      (by positivity : (0 : Int) < 2 * (S * S * S))
    have hcdv2 := cdiv_ge_div (a := (normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du)))
      (by positivity : (0 : Int) < 8 * (S * S * (S * S)))
    push_cast
    calc _ ≤ (((normUpperChecked u2d2).2 : ℝ) / K) * (dR ^ 3 / 2 + dR ^ 4 / 8) :=
          mul_le_mul_of_nonneg_right hd2_norm (by positivity)
      _ = ((((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du) : Int) : ℝ) / ((2 * (S * S * S) : Int) : ℝ) +
           (((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du)) : Int) : ℝ) / ((8 * (S * S * (S * S)) : Int) : ℝ)) / K := by
          dsimp only [dR]; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hcdv1 hcdv2) (le_of_lt hK_pos)
  have he5_bound : (6 * ‖(getC cc 3).toScaled‖ + 24 * ‖(getC cc 4).toScaled‖ +
      60 * ‖(getC cc 5).toScaled‖ + 120 * ‖(getC cc 6).toScaled‖) * (dR ^ 3 / 6) ≤
      (cdiv ((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du)) (6 * (S * S * S)) : ℝ) / K := by
    have hcdv := cdiv_ge_div (a := (computeL3 cc).2 * cd * (pt.du * pt.du * pt.du))
      (by positivity : (0 : Int) < 6 * (S * S * S))
    calc _ ≤ (((computeL3 cc).2 : ℝ) / (S : ℝ)) * (dR ^ 3 / 6) :=
          mul_le_mul_of_nonneg_right hL3_le (by positivity)
      _ = ((((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du) : Int) : ℝ) / ((6 * (S * S * S) : Int) : ℝ)) / K := by
          dsimp only [dR, K]; push_cast; field_simp [ne_of_gt hS_pos, ne_of_gt hcd_posR]
      _ ≤ _ := div_le_div_of_nonneg_right hcdv (le_of_lt hK_pos)
  have hlen_of_eq : ∀ g_cc : List GInt, (g_cc.isEmpty = true ∨ g_cc.length = cc.length) →
      g_cc.isEmpty = false → (g_cc.length = 5 ∨ g_cc.length = 6 ∨ g_cc.length = 7) ∧
      (evalPolyDerivs g_cc pt.a pt.b pt.c).2.2.2 = cd := by
    intro g_cc hor hne
    have heq : g_cc.length = cc.length := by
      rcases hor with h1 | h2
      · simp [hne] at h1
      · exact h2
    have hcd_c := evalPolyDerivs_cd_of_len cc pt.a pt.b pt.c (ne_of_gt hpt_c)
    have hcd_g := evalPolyDerivs_cd_of_len g_cc pt.a pt.b pt.c (ne_of_gt hpt_c)
    rcases schurCohnList_len hsc_true with h5 | h6 | h7
    · exact ⟨Or.inl (heq.trans h5), (hcd_g.1 (heq.trans h5)).trans (hcd_c.1 h5).symm⟩
    · exact ⟨Or.inr (Or.inl (heq.trans h6)), (hcd_g.2.1 (heq.trans h6)).trans (hcd_c.2.1 h6).symm⟩
    · exact ⟨Or.inr (Or.inr (heq.trans h7)), (hcd_g.2.2 (heq.trans h7)).trans (hcd_c.2.2 h7).symm⟩
  set res2 := checkPerturbPt p0.conj r cd d2_cc (computeL2 d2_cc).2 hx2 hy2 r2_ub pt diskMode2
  set res3 := checkPerturbPt p0.conj r cd d3_cc (computeL2 d3_cc).2 hx3 hy3 r3_ub pt false
  have hp2 : 0 ≤ (res2.2.1 : ℝ) + (res2.2.2 : ℝ) ∧
      -((res2.2.1 : ℝ) + (res2.2.2 : ℝ)) / K ≤ (dir * (polyEvalC d2_cc u * dw2)).re :=
    checkPerturbPt_sound hr_pos hr_ge_norm hcd_pos hpt_c hpt_du hpt_u_norm hu hpt_dist
      (hlen_of_eq d2_cc hlen2) hL2_2_ok hdw2_re hdw2_im hdw2_n hr2_nnI hok2
  have hp3 : 0 ≤ (res3.2.1 : ℝ) + (res3.2.2 : ℝ) ∧
      -((res3.2.1 : ℝ) + (res3.2.2 : ℝ)) / K ≤ (dir * (polyEvalC d3_cc u * dw3)).re :=
    checkPerturbPt_sound hr_pos hr_ge_norm hcd_pos hpt_c hpt_du hpt_u_norm hu hpt_dist
      (hlen_of_eq d3_cc hlen3) hL2_3_ok (fun _ => hdw3_re) (fun _ => hdw3_im) hdw3_n hr3_nnI hok3
  have hrem_re : -(((rem_unif * cd : Int) : ℝ) / K) ≤
      (dir * (F u - (polyEvalC cc u + polyEvalC d2_cc u * dw2 + polyEvalC d3_cc u * dw3))).re := by
    have hF := hF_approx u hu hskip
    have hbn : ‖dir * (F u - (polyEvalC cc u + polyEvalC d2_cc u * dw2 + polyEvalC d3_cc u * dw3))‖ ≤
        ((rem_unif * cd : Int) : ℝ) / K := by
      rw [norm_mul]
      calc ‖dir‖ * _ ≤ 1 * ((rem_unif : ℝ) / (S : ℝ)) :=
            mul_le_mul hdir_norm hF (norm_nonneg _) (by norm_num)
        _ = ((rem_unif * cd : Int) : ℝ) / K := by
            dsimp only [K]; push_cast; field_simp [ne_of_gt hS_pos, ne_of_gt hcd_posR]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hbn)).1]
  have hlb_ge : (((target + 1) * cd : Int) : ℝ) / K ≤
      ((p0.normSq / r : Int) : ℝ) / K
      - (cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) : ℝ) / K
      - (cdiv ((if (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
                then (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re else 0) * pt.du * pt.du)
              (2 * r * S * S) : ℝ) / K
      - (cdiv ((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : ℝ) / K
      - ((cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du)) (2 * (S * S * S)) +
          cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : Int) : ℝ) / K
      - (cdiv ((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du)) (6 * (S * S * S)) : ℝ) / K
      - (((res2.2.1 : ℝ) + (res2.2.2 : ℝ)) / K)
      - (((res3.2.1 : ℝ) + (res3.2.2 : ℝ)) / K)
      - ((rem_unif * cd : Int) : ℝ) / K := by
    have hR : (((target + 1) * cd : Int) : ℝ) ≤
        ((p0.normSq / r -
          cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) -
          cdiv ((if (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
                 then (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re else 0) * pt.du * pt.du)
               (2 * r * S * S) -
          cdiv ((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) -
          (cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du)) (2 * (S * S * S)) +
           cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S)))) -
          cdiv ((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du)) (6 * (S * S * S)) -
          res2.2.1 - res2.2.2 - res3.2.1 - res3.2.2 - rem_unif * cd : Int) : ℝ) := Int.cast_le.mpr hlb_int
    have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hK_pos)
    have hEq : (((p0.normSq / r -
          cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) -
          cdiv ((if (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
                 then (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re else 0) * pt.du * pt.du)
               (2 * r * S * S) -
          cdiv ((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) -
          (cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du)) (2 * (S * S * S)) +
           cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S)))) -
          cdiv ((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du)) (6 * (S * S * S)) -
          res2.2.1 - res2.2.2 - res3.2.1 - res3.2.2 - rem_unif * cd : Int) : ℝ) / K) =
        ((p0.normSq / r : Int) : ℝ) / K
        - (cdiv (Int.ofNat (GInt.mul p0.conj ud1).im.natAbs * pt.du) (r * S) : ℝ) / K
        - (cdiv ((if (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re > 0
                  then (GInt.mul p0.conj ud1).re + (GInt.mul p0.conj u2d2).re else 0) * pt.du * pt.du)
                (2 * r * S * S) : ℝ) / K
        - (cdiv ((normUpperChecked ud1).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : ℝ) / K
        - ((cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * pt.du)) (2 * (S * S * S)) +
            cdiv ((normUpperChecked u2d2).2 * (pt.du * pt.du * (pt.du * pt.du))) (8 * (S * S * (S * S))) : Int) : ℝ) / K
        - (cdiv ((computeL3 cc).2 * cd * (pt.du * pt.du * pt.du)) (6 * (S * S * S)) : ℝ) / K
        - (((res2.2.1 : ℝ) + (res2.2.2 : ℝ)) / K)
        - (((res3.2.1 : ℝ) + (res3.2.2 : ℝ)) / K)
        - ((rem_unif * cd : Int) : ℝ) / K := by push_cast; ring
    rw [hEq] at hdiv; exact hdiv
  have htarget_eq : (((target + 1) * cd : Int) : ℝ) / K = ((target + 1 : Int) : ℝ) / (S : ℝ) := by
    dsimp only [K]; push_cast; field_simp [ne_of_gt hS_pos, ne_of_gt hcd_posR]
  have hp2_re : -(((res2.2.1 : ℝ) + (res2.2.2 : ℝ)) / K) ≤ (dir * (polyEvalC d2_cc u * dw2)).re := by
    simpa only [neg_div] using hp2.2
  have hp3_re : -(((res3.2.1 : ℝ) + (res3.2.2 : ℝ)) / K) ≤ (dir * (polyEvalC d3_cc u * dw3)).re := by
    simpa only [neg_div] using hp3.2
  have hP_re : ((target + 1 : Int) : ℝ) / (S : ℝ) ≤ (dir * polyEvalC cc u).re := by
    have hrem_nn_K : 0 ≤ ((rem_unif * cd : Int) : ℝ) / K := by
      push_cast; exact div_nonneg (mul_nonneg hrem_nn (le_of_lt hcd_posR)) (le_of_lt hK_pos)
    have hp2_nn_K : 0 ≤ ((res2.2.1 : ℝ) + (res2.2.2 : ℝ)) / K := div_nonneg hp2.1 (le_of_lt hK_pos)
    have hp3_nn_K : 0 ≤ ((res3.2.1 : ℝ) + (res3.2.2 : ℝ)) / K := div_nonneg hp3.1 (le_of_lt hK_pos)
    linarith only [htan, hP0_re, he1_bound, he2_bound, he3_bound, he4_bound, he5_bound,
      hlb_ge, htarget_eq, hrem_nn_K, hp2_nn_K, hp3_nn_K]
  have hF_re : ((target + 1 : Int) : ℝ) / (S : ℝ) ≤ (dir * F u).re := by
    have hdecomp : dir * F u = dir * polyEvalC cc u +
        dir * (polyEvalC d2_cc u * dw2) +
        dir * (polyEvalC d3_cc u * dw3) +
        dir * (F u - (polyEvalC cc u + polyEvalC d2_cc u * dw2 + polyEvalC d3_cc u * dw3)) := by ring
    rw [hdecomp, Complex.add_re, Complex.add_re, Complex.add_re]
    linarith only [htan, hP0_re, he1_bound, he2_bound, he3_bound, he4_bound, he5_bound,
      hp2_re, hp3_re, hrem_re, hlb_ge, htarget_eq]
  have hconv_re : ((target + 1 : Int) : ℝ) / (S : ℝ) ≤
      (dir * (((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u)).re := by
    have hmul : dir * (((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u) =
        ((1 - t : ℝ) : ℂ) * (dir * polyEvalC cc u) + ((t : ℝ) : ℂ) * (dir * F u) := by ring
    rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith only [ht.1, ht.2, hP_re, hF_re]
  have hnorm_ge : (dir * (((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u)).re ≤
      ‖((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u‖ := by
    calc (dir * _).re ≤ ‖dir * _‖ := Complex.re_le_norm _
      _ = ‖dir‖ * ‖_‖ := norm_mul _ _
      _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hdir_norm (norm_nonneg _)
      _ = ‖_‖ := one_mul _
  exact hconv_re.trans hnorm_ge

/-- **UNIVERSAL HOMOTOPY SOUNDNESS THEOREM (`skipNear1 = false`)**:
    Whenever `checkPolyCircle ... skipNear1=false` returns `true` on a valid unit grid,
    every entire function `F` within `rem_unif / S` of `P + g2*dw2 + g3*dw3` on `‖u‖ = 1`
    is strictly bounded below by `target / S` on the ENTIRE CLOSED UNIT DISK `‖u‖ ≤ 1`! -/
theorem checkPolyCircle_sound
    {cc d2_cc d3_cc : List GInt}
    {hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target : Int}
    {grid : List PythPt} {diskMode2 : Bool}
    (hgrid : ValidUnitGrid grid)
    (hcheck : checkPolyCircle cc d2_cc d3_cc hx2 hy2 r2_ub hx3 hy3 r3_ub rem_unif target grid false diskMode2 = true)
    (dw2 dw3 : ℂ)
    (hdw2_re : diskMode2 = false → |dw2.re| ≤ (hx2 : ℝ) / (S : ℝ))
    (hdw2_im : diskMode2 = false → |dw2.im| ≤ (hy2 : ℝ) / (S : ℝ))
    (hdw2_n : ‖dw2‖ ≤ (r2_ub : ℝ) / (S : ℝ))
    (hdw3_re : |dw3.re| ≤ (hx3 : ℝ) / (S : ℝ))
    (hdw3_im : |dw3.im| ≤ (hy3 : ℝ) / (S : ℝ))
    (hdw3_n : ‖dw3‖ ≤ (r3_ub : ℝ) / (S : ℝ))
    (F : ℂ → ℂ)
    (hF_diff : Differentiable ℂ F)
    (hF_approx : ∀ u : ℂ, ‖u‖ = 1 →
      ‖F u - (polyEvalC cc u + polyEvalC d2_cc u * dw2 + polyEvalC d3_cc u * dw3)‖ ≤
        (rem_unif : ℝ) / (S : ℝ)) :
    ∀ u : ℂ, ‖u‖ ≤ 1 → (target : ℝ) / (S : ℝ) < ‖F u‖ := by
  have hcheck_copy := hcheck
  unfold checkPolyCircle at hcheck_copy
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck_copy
  rcases hcheck_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, htarget_nn⟩, _⟩, _⟩, hsc⟩, _⟩, _⟩, _⟩, _⟩
  have hm_pos : (0 : ℝ) < ((target + 1 : Int) : ℝ) / (S : ℝ) := by
    have h1 : (0 : ℝ) < ((target + 1 : Int) : ℝ) := by exact_mod_cast (show (0 : Int) < target + 1 by omega)
    exact div_pos h1 S_pos_R
  let H : ℝ → ℂ → ℂ := fun t u => ((1 - t : ℝ) : ℂ) * polyEvalC cc u + ((t : ℝ) : ℂ) * F u
  have hH_cont : Continuous (Function.uncurry H) := by
    dsimp only [Function.uncurry, H]
    have hc1 : Continuous (fun p : ℝ × ℂ => ((1 - p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
    have hc2 : Continuous (fun p : ℝ × ℂ => polyEvalC cc p.2) :=
      (polyEvalC_differentiable cc).continuous.comp continuous_snd
    have hc3 : Continuous (fun p : ℝ × ℂ => ((p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hc4 : Continuous (fun p : ℝ × ℂ => F p.2) := hF_diff.continuous.comp continuous_snd
    exact (hc1.mul hc2).add (hc3.mul hc4)
  have hH_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, Differentiable ℂ (H t) := by
    intro t _
    exact ((differentiable_const _).mul (polyEvalC_differentiable cc)).add ((differentiable_const _).mul hF_diff)
  have hH_0 : ∀ u : ℂ, ‖u‖ ≤ 1 → H 0 u ≠ 0 := by
    intro u hu
    simp only [H, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    exact schurCohnList_sound hsc u hu
  have hH_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → ((target + 1 : Int) : ℝ) / (S : ℝ) ≤ ‖H t u‖ := by
    intro t ht u hu
    exact checkPolyCircle_bdy_sound hgrid hcheck dw2 dw3 hdw2_re hdw2_im hdw2_n hdw3_re hdw3_im hdw3_n
      F (fun z hz _ => hF_approx z hz) u hu (fun h => by simp at h) t ht
  have hhom := zero_free_and_lower_bound_of_homotopy zero_lt_one hm_pos hH_cont hH_diff hH_0 hH_bdy
    1 (Set.right_mem_Icc.mpr zero_le_one)
  intro u hu
  have hle := hhom u hu
  simp only [H, sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at hle
  have hlt : (target : ℝ) / (S : ℝ) < ((target + 1 : Int) : ℝ) / (S : ℝ) := by
    apply div_lt_div_of_pos_right _ S_pos_R
    push_cast; linarith
  exact lt_of_lt_of_le hlt hle

end DualSmale
