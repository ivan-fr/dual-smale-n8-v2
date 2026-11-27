/-
  DualSmale/DualSmaleEightComplete.lean

  GRAND UNCONDITIONAL PURE LEAN 4 THEOREM — DUAL SMALE MEAN VALUE CONJECTURE (DEGREE n = 8)

  Main result (`dual_smale_degree_8_complete`):
    For EVERY 7-tuple of nonzero complex numbers `w : Fin 7 → ℂ` (equivalently, every
    degree-8 polynomial `P(z) = z^8 + ...` with `P(0) = 0, P'(0) = 1` and nonzero
    critical points `w_0, ..., w_6`), EITHER
      `∃ j : Fin 7, 1 < ‖8 * dualSmaleQuotient 8 w j‖`
    OR all seven critical points coincide (`∀ j, w j = w 0`, the unique extremal
    polynomial `P(z) = (1 - (1 - z/w_0)^8) * w_0 / 8`, where all 7 quotients equal `1/8`).

  100% verified inside the Lean 4.36.0 kernel:
    * ZERO external Rust or C verifiers
    * ZERO `sorry`, ZERO `admit`, ZERO `native_decide`
    * Strictly standard axioms `[propext, Classical.choice, Quot.sound]`
-/

import DualSmale.TwoVarSoundness
import DualSmale.Stage1Certs
import DualSmale.Stage2Cert
import DualSmale.Stage3Cert0
import DualSmale.Stage3Cert1
import DualSmale.Stage3Cert2
import DualSmale.Stage3Cert3
import DualSmale.Stage3Cert4
import DualSmale.Stage3Cert5
import DualSmale.Stage3Cert6
import DualSmale.Stage3Cert7
import DualSmale.Stage3Cert8
import DualSmale.Stage3Cert9
import DualSmale.Stage3Cert10
import DualSmale.Stage3Cert11
import DualSmale.Stage3Cert12
import DualSmale.Stage3Cert13
import DualSmale.Stage3Cert14
import DualSmale.Stage3Cert15

open scoped BigOperators
open Complex

namespace DualSmale

/-- **Stage 3 Combined Soundness (`C_+ × C_+`)**:
    Assembles the 16 parallel pure-integer kernel shards (`stage3_cert_0 .. stage3_cert_15`)
    into a single unconditional theorem covering all `(w2, w3) ∈ C_+ × C_+` with `‖w3‖ ≤ ‖w2‖`
    and `183/200 < ‖w2‖`! -/
theorem stage3_all_shards_sound {w2 w3 : ℂ} (z : Fin 4 → ℂ)
    (hc2 : InCplus w2) (hc3 : InCplus w3)
    (hord : ‖w3‖ ≤ ‖w2‖) (hr1b : (183 / 200 : ℝ) < ‖w2‖) (hz : ∀ i, ‖z i‖ ≤ ‖w3‖) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 ![1, w2, w3, z 0, z 1, z 2, z 3] j‖ := by
  have hb2 := inCplus_in_rootBox hc2
  have hb3 := inCplus_in_rootBox hc3
  have hc3' : (if false then InCminus w3 else InCplus w3) := hc3
  rcases inBox_splitX hb2 (nh := 458752) (by omega) with hx2L | hx2R
  · rcases inBox_splitY hx2L (nh := 151552) (by omega) with hy2L | hy2R
    · rcases inBox_splitX hb3 (nh := 458752) (by omega) with hx3L | hx3R
      · rcases inBox_splitY hx3L (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree0 _ _ _ _ _ _ _ _ false stage3_cert_0 w2 w3 z hy2L hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree1 _ _ _ _ _ _ _ _ false stage3_cert_1 w2 w3 z hy2L hy3R hc2 hc3' hord hr1b hz
      · rcases inBox_splitY hx3R (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree2 _ _ _ _ _ _ _ _ false stage3_cert_2 w2 w3 z hy2L hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree3 _ _ _ _ _ _ _ _ false stage3_cert_3 w2 w3 z hy2L hy3R hc2 hc3' hord hr1b hz
    · rcases inBox_splitX hb3 (nh := 458752) (by omega) with hx3L | hx3R
      · rcases inBox_splitY hx3L (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree4 _ _ _ _ _ _ _ _ false stage3_cert_4 w2 w3 z hy2R hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree5 _ _ _ _ _ _ _ _ false stage3_cert_5 w2 w3 z hy2R hy3R hc2 hc3' hord hr1b hz
      · rcases inBox_splitY hx3R (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree6 _ _ _ _ _ _ _ _ false stage3_cert_6 w2 w3 z hy2R hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree7 _ _ _ _ _ _ _ _ false stage3_cert_7 w2 w3 z hy2R hy3R hc2 hc3' hord hr1b hz
  · rcases inBox_splitY hx2R (nh := 151552) (by omega) with hy2L | hy2R
    · rcases inBox_splitX hb3 (nh := 458752) (by omega) with hx3L | hx3R
      · rcases inBox_splitY hx3L (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree8 _ _ _ _ _ _ _ _ false stage3_cert_8 w2 w3 z hy2L hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree9 _ _ _ _ _ _ _ _ false stage3_cert_9 w2 w3 z hy2L hy3R hc2 hc3' hord hr1b hz
      · rcases inBox_splitY hx3R (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree10 _ _ _ _ _ _ _ _ false stage3_cert_10 w2 w3 z hy2L hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree11 _ _ _ _ _ _ _ _ false stage3_cert_11 w2 w3 z hy2L hy3R hc2 hc3' hord hr1b hz
    · rcases inBox_splitX hb3 (nh := 458752) (by omega) with hx3L | hx3R
      · rcases inBox_splitY hx3L (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree12 _ _ _ _ _ _ _ _ false stage3_cert_12 w2 w3 z hy2R hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree13 _ _ _ _ _ _ _ _ false stage3_cert_13 w2 w3 z hy2R hy3R hc2 hc3' hord hr1b hz
      · rcases inBox_splitY hx3R (nh := 151552) (by omega) with hy3L | hy3R
        · exact checkTwoVarTree_sound stage3Tree14 _ _ _ _ _ _ _ _ false stage3_cert_14 w2 w3 z hy2R hy3L hc2 hc3' hord hr1b hz
        · exact checkTwoVarTree_sound stage3Tree15 _ _ _ _ _ _ _ _ false stage3_cert_15 w2 w3 z hy2R hy3R hc2 hc3' hord hr1b hz

/-- **Stage 1b Exceeds-One (`‖w_k‖ ≤ 183 / 200` for `k = 1..6`)**:
    Applies 6-variable GWS collapse on `D(0, 183/200)` + `stage1b_cert`! -/
private lemma stage1b_exceeds_one (z : Fin 6 → ℂ) (hz : ∀ i, ‖z i‖ ≤ 183 / 200) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 ![1, z 0, z 1, z 2, z 3, z 4, z 5] j‖ := by
  refine ⟨0, ?_⟩
  let w : Fin 7 → ℂ := ![1, z 0, z 1, z 2, z 3, z 4, z 5]
  let w' : Fin 7 → ℂ := fun i => if h : (i : ℕ) < 6 then z ⟨i, h⟩ else 1
  have hperm : dualSmaleQuotient 8 w 0 = P1Form 8 z := by
    have hP1 := dualSmaleQuotient_at_one 8 (by omega) w' rfl
    let f : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 0]
    let g : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
    let σ : Equiv.Perm (Fin 7) :=
      { toFun := f, invFun := g,
        left_inv := by intro i; fin_cases i <;> rfl,
        right_inv := by intro i; fin_cases i <;> rfl }
    have hcomp : w ∘ σ = w' := by ext i; fin_cases i <;> rfl
    have h0 : σ (Fin.last 6) = 0 := rfl
    rw [← h0, ← dualSmaleQuotient_perm (n := 8) w σ (Fin.last 6), hcomp]
    have hz_eq : (fun i : Fin (8 - 2) => w' ⟨i.1, by omega⟩) = z := by ext i; simp [w']
    simpa [hz_eq] using hP1
  -- 6-variable GWS collapse of `105 * 8 * P1Form 8 z` on `D(0, 183/200)`!
  let c : ℕ → ℂ
    | 0 => 420 | 1 => -140 | 2 => 70 | 3 => -42 | 4 => 28 | 5 => -20 | 6 => 15 | _ => 0
  have hsym : (105 : ℂ) * 8 * P1Form 8 z = symMultiaffine 6 c z := by
    rw [exact_p1_deg8_integer_identity z]
    unfold symMultiaffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c]
    have he0 : elemSym 6 z 0 = 1 := rfl
    rw [he0]; ring
  rcases grace_walsh_szego_disk (m := 6) (by omega) (by norm_num : (0 : ℝ) < 183 / 200) c z hz with ⟨v, hv, heq⟩
  have hdiag : symMultiaffine 6 c (fun _ => v) =
      420 - 840 * v + 1050 * v ^ 2 - 840 * v ^ 3 + 420 * v ^ 4 - 120 * v ^ 5 + 15 * v ^ 6 := by
    have he : ∀ k, elemSym 6 (fun _ : Fin 6 => v) k = (Nat.choose 6 k : ℂ) * v ^ k := fun k => elemSym_const 6 v k
    unfold symMultiaffine
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, c]
    norm_num [Nat.choose]; ring
  set u : ℂ := v / (183 / 200 : ℂ)
  have hu : ‖u‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_div, show ‖(183 / 200 : ℂ)‖ = 183 / 200 by norm_num]
    exact (div_le_one (by norm_num)).mpr hv
  have hv_eq : (183 / 200 : ℂ) * u = v := by dsimp only [u]; field_simp
  have hgt := stage1b_sound stage1b_cert u hu
  rw [hv_eq, ← hdiag, ← heq, ← hsym, ← hperm] at hgt
  have hmul : (105 : ℂ) * 8 * dualSmaleQuotient 8 w 0 = (105 : ℂ) * ((8 : ℂ) * dualSmaleQuotient 8 w 0) := by ring
  rw [hmul, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num] at hgt
  linarith

/-- **Non-`C_+` Exceeds-One (`a ∈ D \ C_+`, `Im(a) ≥ 0`, `a ≠ 1`)**:
    Dispatches directly to Stage 0 (`stage0_full_ball_sound`) for `‖a - 1‖ ≤ 1/20`
    and Stage 1c (`checkStage1cTree_sound`) for `1/20 < ‖a - 1‖`! -/
private lemma nonCplus_exceeds_one {a : ℂ} (z : Fin 5 → ℂ)
    (ha_n : ‖a‖ ≤ 1) (ha_im : 0 ≤ a.im) (ha_ne1 : a ≠ 1) (ha_ne0 : a ≠ 0)
    (hnotC : ¬ InCplus a) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 ![1, a, z 0, z 1, z 2, z 3, z 4] j‖ := by
  apply one_var_gws_combo_exceeds_one ha_ne0 z zero_lt_one hz 0
  intro v hv
  simp only [norm_zero, add_zero, mul_one, zero_mul]
  by_cases hball : ‖a - 1‖ ≤ 1 / 20
  · exact stage0_full_ball_sound stage0Box_cert stage0A1_cert ha_n hball ha_im hv (Or.inl ha_ne1)
  · have hinbox : InBox 0 524288 1048576 524288 a := by
      have hre := abs_le.mp ((Complex.abs_re_le_norm a).trans ha_n)
      have him := (abs_le.mp ((Complex.abs_im_le_norm a).trans ha_n)).2
      unfold InBox S; norm_num; exact ⟨hre.1, hre.2, ha_im, him⟩
    exact checkStage1cTree_sound stage1cTree 0 524288 1048576 524288 stage1c_cert a v hinbox ha_n hnotC (lt_of_not_ge hball) hv

/-- **Double-Crit Exceeds-One (`w_0 = w_1 = 1, w_2 ∈ C_+`)**:
    Applies 4-variable GWS collapse (`α = (1, 0, 0)`) + `doubleCrit_cert`! -/
private lemma doubleCrit_exceeds_one {a : ℂ} (z : Fin 4 → ℂ) (ha : InCplus a) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 ![1, 1, a, z 0, z 1, z 2, z 3] j‖ := by
  apply two_var_gws_exceeds_one one_ne_zero (inCplus_ne_zero ha) z zero_lt_one hz 1 0 0
  intro v hv
  simp only [norm_one, norm_zero, add_zero, mul_one, one_mul, zero_mul]
  exact checkDoubleCritTree_sound doubleCritTree 16384 745472 917504 303104 doubleCrit_cert a v (inCplus_in_rootBox ha) hv

/-- Helper: conjugation invariance of `∃ j, 1 < ‖8 * dualSmaleQuotient 8 w j‖`. -/
private lemma exists_gt_one_of_conj (w : Fin 7 → ℂ)
    (h : ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 (fun k => starRingEnd ℂ (w k)) j‖) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ := by
  rcases h with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [dualSmaleQuotient_conj] at hj
  have h8 : (8 : ℂ) * starRingEnd ℂ (dualSmaleQuotient 8 w j) =
      starRingEnd ℂ ((8 : ℂ) * dualSmaleQuotient 8 w j) := by rw [map_mul, map_ofNat]
  rw [h8, Complex.norm_conj] at hj
  exact hj

/-- Helper: permutation invariance of `∃ j, 1 < ‖8 * dualSmaleQuotient 8 w j‖`. -/
private lemma exists_gt_one_of_perm (w : Fin 7 → ℂ) (σ : Equiv.Perm (Fin 7))
    (h : ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 (w ∘ σ) j‖) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ := by
  rcases h with ⟨j, hj⟩
  rw [dualSmaleQuotient_perm (n := 8) w σ j] at hj
  exact ⟨σ j, hj⟩

/-- Helper: given `u : Fin 7 → ℂ` with `u 0 = 1, u 1 = 1, ∀ i, ‖u i‖ ≤ 1, ∀ i, u i ≠ 0` and
    some `k : Fin 7` with `u k ≠ 1`, proves `∃ j, 1 < ‖8 * dualSmaleQuotient 8 u j‖`! -/
private lemma double_one_case (u : Fin 7 → ℂ) (hu0 : u 0 = 1) (hu1 : u 1 = 1)
    (hun : ∀ i, ‖u i‖ ≤ 1) (hune : ∀ i, u i ≠ 0) {k : Fin 7} (hk : u k ≠ 1) :
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 u j‖ := by
  have hk0 : k ≠ 0 := fun h => hk (h ▸ hu0)
  have hk1 : k ≠ 1 := fun h => hk (h ▸ hu1)
  -- Swap `2` and `k` so slot 2 holds `a = u k ≠ 1` while slots 0, 1 stay `1`!
  let σ : Equiv.Perm (Fin 7) := Equiv.swap 2 k
  apply exists_gt_one_of_perm u σ
  set v : Fin 7 → ℂ := u ∘ σ
  have hv0 : v 0 = 1 := by
    have : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hk0.symm
    simp [v, this, hu0]
  have hv1 : v 1 = 1 := by
    have : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hk1.symm
    simp [v, this, hu1]
  have hv2 : v 2 = u k := by simp [v, σ]
  have hvn : ∀ i, ‖v i‖ ≤ 1 := fun i => hun (σ i)
  have hvne : ∀ i, v i ≠ 0 := fun i => hune (σ i)
  -- Conjugate if `(v 2).im < 0` so `a` has `0 ≤ a.im`!
  suffices hpos : ∀ w : Fin 7 → ℂ, w 0 = 1 → w 1 = 1 → (∀ i, ‖w i‖ ≤ 1) → (∀ i, w i ≠ 0) →
      w 2 ≠ 1 → 0 ≤ (w 2).im → ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ by
    rcases le_or_gt 0 (v 2).im with him | him
    · exact hpos v hv0 hv1 hvn hvne (hv2 ▸ hk) him
    · apply exists_gt_one_of_conj v
      apply hpos (fun i => starRingEnd ℂ (v i)) (by simp [hv0]) (by simp [hv1])
        (fun i => by simp [hvn i]) (fun i => by simp [hvne i])
        (by intro h1; apply hk; rw [← hv2]; simpa using congrArg (starRingEnd ℂ) h1)
        (by simp; linarith)
  intro w hw0 hw1 hwn hwne hw2_ne1 hw2_im
  by_cases hC : InCplus (w 2)
  · have hvec : w = ![1, 1, w 2, w 3, w 4, w 5, w 6] := by
      ext i; fin_cases i <;> simp [hw0, hw1]
    rw [hvec]
    exact doubleCrit_exceeds_one ![w 3, w 4, w 5, w 6] hC (fun i => by fin_cases i <;> exact hwn _)
  · -- Swap slots 1 and 2 so slot 1 holds `w 2 ∉ C_+`, `w 2 ≠ 1`!
    apply exists_gt_one_of_perm w (Equiv.swap 1 2)
    have hvec : w ∘ Equiv.swap 1 2 = ![1, w 2, 1, w 3, w 4, w 5, w 6] := by
      have hsw : ∀ i : Fin 7, Equiv.swap (1 : Fin 7) 2 i = ![0, 2, 1, 3, 4, 5, 6] i := by
        intro i; fin_cases i <;> decide
      ext i; simp only [Function.comp_apply, hsw]; fin_cases i <;> simp [hw0, hw1]
    rw [hvec]
    exact nonCplus_exceeds_one ![1, w 3, w 4, w 5, w 6] (hwn 2) hw2_im hw2_ne1 (hwne 2) hC
      (fun i => by fin_cases i <;> simp [hwn])

/-- **Ordered Core Theorem**:
    Given `u = ![1, w2, w3, z0, z1, z2, z3]` with `‖z i‖ ≤ ‖w3‖ ≤ ‖w2‖ ≤ 1`,
    all entries nonzero, and `0 ≤ w2.im`, proves either `∃ j, 1 < ‖8 * q_j‖` or `∀ j, u j = 1`! -/
private lemma ordered_core (w2 w3 : ℂ) (z : Fin 4 → ℂ)
    (hw2_n : ‖w2‖ ≤ 1) (hw2_im : 0 ≤ w2.im) (hord : ‖w3‖ ≤ ‖w2‖)
    (hz : ∀ i, ‖z i‖ ≤ ‖w3‖) (hw2_ne : w2 ≠ 0) (hw3_ne : w3 ≠ 0) (hz_ne : ∀ i, z i ≠ 0) :
    let u : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    (∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 u j‖) ∨ (∀ j : Fin 7, u j = 1) := by
  intro u
  by_cases hall : ∀ j : Fin 7, u j = 1
  · exact Or.inr hall
  · left
    have hun : ∀ i : Fin 7, ‖u i‖ ≤ 1 := by
      intro i; fin_cases i
      · simp [u]
      · exact hw2_n
      · exact hord.trans hw2_n
      · exact ((hz 0).trans hord).trans hw2_n
      · exact ((hz 1).trans hord).trans hw2_n
      · exact ((hz 2).trans hord).trans hw2_n
      · exact ((hz 3).trans hord).trans hw2_n
    have hune : ∀ i : Fin 7, u i ≠ 0 := by
      intro i; fin_cases i <;> simp [u, hw2_ne, hw3_ne, hz_ne]
    -- Stage 1b cut: `‖w2‖ ≤ 183 / 200`!
    by_cases hr1b : ‖w2‖ ≤ 183 / 200
    · exact stage1b_exceeds_one ![w2, w3, z 0, z 1, z 2, z 3] (fun i => by
        fin_cases i
        · exact hr1b
        · exact hord.trans hr1b
        · exact ((hz 0).trans hord).trans hr1b
        · exact ((hz 1).trans hord).trans hr1b
        · exact ((hz 2).trans hord).trans hr1b
        · exact ((hz 3).trans hord).trans hr1b)
    · -- `183 / 200 < ‖w2‖`!
      by_cases hw2_1 : w2 = 1
      · push Not at hall
        rcases hall with ⟨k, hk⟩
        exact double_one_case u rfl hw2_1 hun hune hk
      · by_cases hC2 : InCplus w2
        · -- `w2 ∈ C_+`! Now case-split on `w3`!
          by_cases hC3p : InCplus w3
          · -- Stage 3 (`C_+ × C_+`)!
            exact stage3_all_shards_sound z hC2 hC3p hord (lt_of_not_ge hr1b) hz
          · by_cases hC3m : InCminus w3
            · -- Stage 2 (`C_+ × C_-`)!
              exact checkTwoVarTree_sound stage2Tree 16384 745472 917504 303104 16384 (-745472) 917504 303104
                true stage2_cert w2 w3 z (inCplus_in_rootBox hC2) (inCminus_in_rootBox hC3m)
                hC2 hC3m hord (lt_of_not_ge hr1b) hz
            · -- `w3 ∉ C_+ ∪ C_-`!
              by_cases hw3_1 : w3 = 1
              · -- `w0 = 1, w3 = 1, w2 ∈ C_+` -> Double-crit!
                apply exists_gt_one_of_perm u (Equiv.swap 1 2)
                have hvec : u ∘ Equiv.swap 1 2 = ![1, 1, w2, z 0, z 1, z 2, z 3] := by
                  have hsw : ∀ i : Fin 7, Equiv.swap (1 : Fin 7) 2 i = ![0, 2, 1, 3, 4, 5, 6] i := by
                    intro i; fin_cases i <;> decide
                  ext i; simp only [Function.comp_apply, hsw]; fin_cases i <;> simp [u, hw3_1]
                rw [hvec]
                exact doubleCrit_exceeds_one z hC2 (fun i => ((hz i).trans hord).trans hw2_n)
              · -- Swap `w2` and `w3`, conjugate if `w3.im < 0` -> `nonCplus_exceeds_one`!
                apply exists_gt_one_of_perm u (Equiv.swap 1 2)
                have hvec : u ∘ Equiv.swap 1 2 = ![1, w3, w2, z 0, z 1, z 2, z 3] := by
                  ext i; fin_cases i <;> rfl
                rw [hvec]
                rcases le_or_gt 0 w3.im with him3 | him3
                · exact nonCplus_exceeds_one ![w2, z 0, z 1, z 2, z 3] (hord.trans hw2_n) him3 hw3_1 hw3_ne hC3p
                    (fun i => by fin_cases i <;> first | exact hw2_n | exact ((hz _).trans hord).trans hw2_n)
                · apply exists_gt_one_of_conj ![1, w3, w2, z 0, z 1, z 2, z 3]
                  have hconj : (fun k => starRingEnd ℂ ((![1, w3, w2, z 0, z 1, z 2, z 3] : Fin 7 → ℂ) k)) =
                      ![1, starRingEnd ℂ w3, starRingEnd ℂ w2, starRingEnd ℂ (z 0), starRingEnd ℂ (z 1),
                        starRingEnd ℂ (z 2), starRingEnd ℂ (z 3)] := by
                    ext i; fin_cases i <;> simp
                  rw [hconj]
                  exact nonCplus_exceeds_one ![starRingEnd ℂ w2, starRingEnd ℂ (z 0), starRingEnd ℂ (z 1),
                    starRingEnd ℂ (z 2), starRingEnd ℂ (z 3)]
                    (by simpa [Complex.norm_conj] using hord.trans hw2_n)
                    (by simp; linarith)
                    (by intro h1; apply hw3_1; simpa using congrArg (starRingEnd ℂ) h1)
                    (by simpa using hw3_ne)
                    hC3m
                    (fun i => by fin_cases i <;> simp [hw2_n, ((hz _).trans hord).trans hw2_n])
        · -- `w2 ∉ C_+`, `w2 ≠ 1`, `0 ≤ w2.im` -> Stage 0 / Stage 1c!
          exact nonCplus_exceeds_one ![w3, z 0, z 1, z 2, z 3] hw2_n hw2_im hw2_1 hw2_ne hC2
            (fun i => by fin_cases i <;> first | exact hord.trans hw2_n | exact ((hz _).trans hord).trans hw2_n)

/-- **GRAND UNCONDITIONAL THEOREM — DUAL SMALE MEAN VALUE CONJECTURE FOR DEGREE `n = 8`**:
    For every 7-tuple of nonzero complex numbers `w : Fin 7 → ℂ`, either at least one
    critical value satisfies `1 < ‖8 * dualSmaleQuotient 8 w j‖`, or all seven critical
    points coincide (`∀ j, w j = w 0`, the unique extremal configuration `(z - w_0)^8`). -/
theorem dual_smale_degree_8_complete (w : Fin 7 → ℂ) (hw : ∀ j, w j ≠ 0) :
    (∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖) ∨
    (∀ j : Fin 7, w j = w 0) := by
  -- Step 1: Pick `i0` maximizing `‖w i‖`, permute to index `0`, and normalize by `w i0`!
  rcases Finset.exists_max_image Finset.univ (fun i : Fin 7 => ‖w i‖) Finset.univ_nonempty with ⟨i0, _, hi0_max⟩
  let σ0 : Equiv.Perm (Fin 7) := Equiv.swap 0 i0
  set c0 : ℂ := w i0
  have hc0 : c0 ≠ 0 := hw i0
  set u0 : Fin 7 → ℂ := fun k => (w ∘ σ0) k / c0
  have hu0_0 : u0 0 = 1 := by simp [u0, σ0, c0, div_self hc0]
  have hu0_n : ∀ i, ‖u0 i‖ ≤ 1 := by
    intro i; dsimp only [u0]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hc0)]
    exact hi0_max (σ0 i) (Finset.mem_univ _)
  have hu0_ne : ∀ i, u0 i ≠ 0 := fun i => div_ne_zero (hw (σ0 i)) hc0
  -- Step 2: Pick `i1 ∈ {1..6}` maximizing `‖u0 i‖`, swap `1` and `i1`!
  let S1 : Finset (Fin 7) := Finset.univ.erase 0
  have hS1_ne : S1.Nonempty := ⟨1, by decide⟩
  rcases Finset.exists_max_image S1 (fun i => ‖u0 i‖) hS1_ne with ⟨i1, hi1_mem, hi1_max⟩
  have hi1_ne0 : i1 ≠ 0 := (Finset.mem_erase.mp hi1_mem).1
  let σ1 : Equiv.Perm (Fin 7) := Equiv.swap 1 i1
  set u1 : Fin 7 → ℂ := u0 ∘ σ1
  have hu1_0 : u1 0 = 1 := by
    have : σ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_ne0.symm
    simp [u1, this, hu0_0]
  have hu1_max : ∀ i : Fin 7, i ≠ 0 → ‖u1 i‖ ≤ ‖u1 1‖ := by
    intro i hi
    have hsi : σ1 i ∈ S1 := by
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have h0' : σ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_ne0.symm
      exact hi (σ1.injective (h0.trans h0'.symm))
    have h1 : σ1 1 = i1 := Equiv.swap_apply_left 1 i1
    simpa [u1, h1] using hi1_max (σ1 i) hsi
  -- Step 3: Pick `i2 ∈ {2..6}` maximizing `‖u1 i‖`, swap `2` and `i2`!
  let S2 : Finset (Fin 7) := (Finset.univ.erase 0).erase 1
  have hS2_ne : S2.Nonempty := ⟨2, by decide⟩
  rcases Finset.exists_max_image S2 (fun i => ‖u1 i‖) hS2_ne with ⟨i2, hi2_mem, hi2_max⟩
  have hi2_ne1 : i2 ≠ 1 := (Finset.mem_erase.mp hi2_mem).1
  have hi2_ne0 : i2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2_mem).2).1
  let σ2 : Equiv.Perm (Fin 7) := Equiv.swap 2 i2
  set u2 : Fin 7 → ℂ := u1 ∘ σ2
  have hu2_0 : u2 0 = 1 := by
    have : σ2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne0.symm
    simp [u2, this, hu1_0]
  have hu2_1 : u2 1 = u1 1 := by
    have : σ2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne1.symm
    simp [u2, this]
  have hu2_n1 : ‖u2 1‖ ≤ 1 := by rw [hu2_1]; exact hu0_n (σ1 1)
  have hu2_ord : ‖u2 2‖ ≤ ‖u2 1‖ := by
    rw [hu2_1]; exact hu1_max (σ2 2) (by simpa [σ2] using hi2_ne0)
  have hu2_z : ∀ i : Fin 4, ‖(![u2 3, u2 4, u2 5, u2 6] : Fin 4 → ℂ) i‖ ≤ ‖u2 2‖ := by
    have hge : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → ‖u2 k‖ ≤ ‖u2 2‖ := by
      intro k hk0 hk1
      have hsk : σ2 k ∈ S2 := by
        rw [Finset.mem_erase, Finset.mem_erase]
        have h0' : σ2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne0.symm
        have h1' : σ2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hi2_ne1.symm
        exact ⟨fun h => hk1 (σ2.injective (h.trans h1'.symm)),
               fun h => hk0 (σ2.injective (h.trans h0'.symm)), Finset.mem_univ _⟩
      have h2 : σ2 2 = i2 := Equiv.swap_apply_left 2 i2
      simpa [u2, h2] using hi2_max (σ2 k) hsk
    intro i; fin_cases i
    · exact hge 3 (by decide) (by decide)
    · exact hge 4 (by decide) (by decide)
    · exact hge 5 (by decide) (by decide)
    · exact hge 6 (by decide) (by decide)
  have hu2_ne : ∀ i, u2 i ≠ 0 := fun i => hu0_ne (σ1 (σ2 i))
  have hu2_vec : u2 = ![1, u2 1, u2 2, u2 3, u2 4, u2 5, u2 6] := by
    ext i; fin_cases i <;> simp [hu2_0]
  -- Helper lifting result from `u2` (or `conj u2`) back to `w`!
  have hlift : (∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 u2 j‖) ∨ (∀ j : Fin 7, u2 j = 1) →
      (∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖) ∨ (∀ j : Fin 7, w j = w 0) := by
    rintro (hex | hall)
    · left
      have h1 : ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 u0 j‖ :=
        exists_gt_one_of_perm u0 σ1 (exists_gt_one_of_perm u1 σ2 hex)
      rcases h1 with ⟨j, hj⟩
      have hsc := dualSmaleQuotient_scale (n := 8) (w ∘ σ0) hc0 j
      rw [show u0 = (fun k => (w ∘ σ0) k / c0) from rfl, hsc] at hj
      exact exists_gt_one_of_perm w σ0 ⟨j, hj⟩
    · right
      have hall0 : ∀ k : Fin 7, w k = c0 := by
        intro k
        have hk := hall (σ2.symm (σ1.symm (σ0.symm k)))
        simp only [u2, u1, u0, Function.comp_apply, Equiv.apply_symm_apply] at hk
        exact (div_eq_one_iff_eq hc0).mp hk
      intro j; rw [hall0 j, hall0 0]
  apply hlift
  rcases le_or_gt 0 (u2 1).im with him | him
  · rw [hu2_vec]
    exact ordered_core (u2 1) (u2 2) ![u2 3, u2 4, u2 5, u2 6] hu2_n1 him hu2_ord hu2_z
      (hu2_ne 1) (hu2_ne 2) (fun i => by fin_cases i <;> exact hu2_ne _)
  · have hres := ordered_core (starRingEnd ℂ (u2 1)) (starRingEnd ℂ (u2 2))
      ![starRingEnd ℂ (u2 3), starRingEnd ℂ (u2 4), starRingEnd ℂ (u2 5), starRingEnd ℂ (u2 6)]
      (by simpa [Complex.norm_conj] using hu2_n1) (by simp; linarith)
      (by simpa [Complex.norm_conj] using hu2_ord)
      (fun i => by have hi := hu2_z i; fin_cases i <;> simpa [Complex.norm_conj] using hi)
      (by simpa using hu2_ne 1) (by simpa using hu2_ne 2)
      (fun i => by fin_cases i <;> simpa using hu2_ne _)
    have hconj_vec : (fun k => starRingEnd ℂ (u2 k)) =
        ![1, starRingEnd ℂ (u2 1), starRingEnd ℂ (u2 2), starRingEnd ℂ (u2 3),
          starRingEnd ℂ (u2 4), starRingEnd ℂ (u2 5), starRingEnd ℂ (u2 6)] := by
      ext i; fin_cases i <;> simp [hu2_0]
    dsimp only at hres
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    rw [← hconj_vec] at hres
    rcases hres with hex | hall
    · exact Or.inl (exists_gt_one_of_conj u2 hex)
    · right; intro j
      have hj := congrArg (starRingEnd ℂ) (hall j)
      simpa using hj

end DualSmale
