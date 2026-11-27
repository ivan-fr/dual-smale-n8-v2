/-
  DualSmale/SchurCohn.lean

  Self-contained, zero-trigonometry complex analysis toolkit for pure Lean 4 certification:
    1. `min_modulus_closedBall`: Minimum modulus principle on a closed disk `‖z‖ ≤ R`
       derived directly from Mathlib4's `Complex.norm_le_of_forall_mem_frontier_norm_le`.
    2. `zero_free_and_lower_bound_of_homotopy`: Clopen-connectedness + Minimum Modulus
       homotopy theorem (zero winding numbers, zero Rouché API required!).
    3. `schur_cohn_step` and unrolled `schur_cohn_deg1` .. `schur_cohn_deg6`:
       Exact algebraic Schur-Cohn zero-freeness criteria on the closed unit disk `‖u‖ ≤ 1`.
    4. `unit_circle_arc_chord_bound` & `unit_circle_q1_list_cover` & `unit_circle_4quad_cover`:
       Pure-algebra (zero `sin`/`cos`/`Real.pi`) covering of `‖u‖ = 1` by rational
       Pythagorean-triple points with sharp chord bound `‖u - u_j‖ ≤ (53/100) * ‖u_{j+1} - u_j‖`.
    5. `poly_arc_tangent_lower_bound`:
       Exact curvature-aware zero-trig lower bound for `Re(dir * P(u))` on an arc `‖u - u_j‖ ≤ d`
       of the unit circle `‖u‖ = 1`.
-/

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

open scoped BigOperators
open Complex Metric Set Filter Topology

namespace DualSmale

/-- **Minimum Modulus Principle on a closed disk `‖z‖ ≤ R`**:
    If `g : ℂ → ℂ` is entire, zero-free on `‖z‖ ≤ R` (`R > 0`), and satisfies `m ≤ ‖g z‖`
    on the boundary circle `‖z‖ = R` (`m > 0`), then `m ≤ ‖g z‖` on the entire closed disk `‖z‖ ≤ R`. -/
theorem min_modulus_closedBall {g : ℂ → ℂ} {R m : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hg : Differentiable ℂ g)
    (hno : ∀ z : ℂ, ‖z‖ ≤ R → g z ≠ 0)
    (hbdy : ∀ z : ℂ, ‖z‖ = R → m ≤ ‖g z‖) :
    ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖g z‖ := by
  have hcl : closure (ball (0 : ℂ) R) = closedBall (0 : ℂ) R :=
    closure_ball 0 (ne_of_gt hR)
  have hfr : frontier (ball (0 : ℂ) R) = sphere (0 : ℂ) R :=
    frontier_ball 0 (ne_of_gt hR)
  have hdiff : DiffContOnCl ℂ (fun z => (g z)⁻¹) (ball (0 : ℂ) R) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hz_le : ‖z‖ ≤ R := by
        rw [mem_ball_zero_iff] at hz; exact le_of_lt hz
      exact (hg.differentiableAt.inv (hno z hz_le)).differentiableWithinAt
    · intro z hz
      rw [hcl, mem_closedBall_zero_iff] at hz
      exact (hg.continuous.continuousAt.inv₀ (hno z hz)).continuousWithinAt
  have hC : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖(g z)⁻¹‖ ≤ m⁻¹ := by
    intro z hz
    rw [hfr, mem_sphere_zero_iff_norm] at hz
    rw [norm_inv]
    exact inv_anti₀ hm (hbdy z hz)
  intro z hz
  have hz_cl : z ∈ closure (ball (0 : ℂ) R) := by
    rw [hcl, mem_closedBall_zero_iff]; exact hz
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hC hz_cl
  rw [norm_inv] at hle
  have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hno z hz)
  exact (inv_le_inv₀ hgz_pos hm).mp hle

/-- **Homotopy Zero-Freeness and Uniform Lower Bound Theorem**:
    If `F : ℝ → ℂ → ℂ` is jointly continuous, entire in `z` for each `t ∈ [0, 1]`,
    zero-free on `‖z‖ ≤ R` at `t = 0`, and satisfies `m ≤ ‖F t z‖` (`m > 0`) for all
    `t ∈ [0, 1]` and all boundary points `‖z‖ = R`, then `m ≤ ‖F t z‖` for ALL
    `t ∈ [0, 1]` and ALL `‖z‖ ≤ R`! -/
theorem zero_free_and_lower_bound_of_homotopy {F : ℝ → ℂ → ℂ} {R m : ℝ}
    (hR : 0 < R) (hm : 0 < m)
    (hcont : Continuous (Function.uncurry F))
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t))
    (h0 : ∀ z : ℂ, ‖z‖ ≤ R → F 0 z ≠ 0)
    (hbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = R → m ≤ ‖F t z‖) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t z‖ := by
  let I := Icc (0 : ℝ) 1
  let S : Set I := {t | ∀ z : ℂ, ‖z‖ ≤ R → F t.1 z ≠ 0}
  have hS_eq : S = {t : I | ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t.1 z‖} := by
    ext t
    constructor
    · intro ht
      exact min_modulus_closedBall hR hm (hdiff t.1 t.2) ht (hbdy t.1 t.2)
    · intro ht z hz hzero
      have hle := ht z hz
      rw [hzero, norm_zero] at hle
      linarith
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    have : {t : I | ∀ z : ℂ, ‖z‖ ≤ R → m ≤ ‖F t.1 z‖} =
        ⋂ z ∈ closedBall (0 : ℂ) R, {t : I | m ≤ ‖F t.1 z‖} := by
      ext t; simp
    rw [this]
    refine isClosed_biInter fun z _ => ?_
    have hcz : Continuous (fun t : I => ‖F t.1 z‖) :=
      (hcont.comp (continuous_subtype_val.prodMk continuous_const)).norm
    exact isClosed_le continuous_const hcz
  have hS_open : IsOpen S := by
    rw [← isClosed_compl_iff]
    have : CompactSpace (closedBall (0 : ℂ) R) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
    let Z : Set (I × closedBall (0 : ℂ) R) := {p | F p.1.1 p.2.1 = 0}
    have hZ_closed : IsClosed Z := by
      have hcp : Continuous (fun p : I × closedBall (0 : ℂ) R => F p.1.1 p.2.1) :=
        hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq hcp continuous_const
    have hcompl : Sᶜ = Prod.fst '' Z := by
      ext t
      constructor
      · intro ht
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at ht
        rcases ht with ⟨z, hz, hfz⟩
        exact ⟨⟨t, ⟨z, mem_closedBall_zero_iff.mpr hz⟩⟩, hfz, rfl⟩
      · rintro ⟨⟨t', ⟨z, hz⟩⟩, hfz, rfl⟩
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
        exact ⟨z, mem_closedBall_zero_iff.mp hz, hfz⟩
    rw [hcompl]
    exact isClosedMap_fst_of_compactSpace Z hZ_closed
  have hS_ne : S.Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, h0⟩
  have : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht z hz
  have hmem : (⟨t, ht⟩ : I) ∈ S := by rw [hS_univ]; trivial
  rw [hS_eq] at hmem
  exact hmem z hz

private lemma continuous_poly_sum {n : ℕ} (c : Fin n → ℂ) :
    Continuous (fun z : ℂ => ∑ k : Fin n, c k * z ^ (k : ℕ)) := by
  classical
  have : ∀ s : Finset (Fin n), Continuous (fun z : ℂ => ∑ k ∈ s, c k * z ^ (k : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pow _)).add ih
  exact this Finset.univ

/-- **Schur-Cohn Reduction Step (Arbitrary Degree `d`)**:
    Given coefficients `a : Fin (d + 1) → ℂ`, let `P(z) = ∑_{k=0}^d a_k z^k` and
    `TP(z) = ∑_{k=0}^{d-1} (conj(a_0) a_k - a_d conj(a_{d-k})) z^k`.
    If `‖a_d‖ < ‖a_0‖` and `TP` has no zeros on `‖z‖ ≤ 1`, then `P` has no zeros on `‖z‖ ≤ 1`! -/
theorem schur_cohn_step {d : ℕ} (a : Fin (d + 1) → ℂ)
    (hnorm : ‖a (Fin.last d)‖ < ‖a 0‖)
    (hTP : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (∑ k : Fin d, (starRingEnd ℂ (a 0) * a k.castSucc -
        a (Fin.last d) * starRingEnd ℂ (a k.rev.succ)) * z ^ (k : ℕ)) ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → (∑ k : Fin (d + 1), a k * z ^ (k : ℕ)) ≠ 0 := by
  let P : ℂ → ℂ := fun z => ∑ k : Fin (d + 1), a k * z ^ (k : ℕ)
  let Pstar : ℂ → ℂ := fun z => ∑ k : Fin (d + 1), starRingEnd ℂ (a k.rev) * z ^ (k : ℕ)
  let TP : ℂ → ℂ := fun z => ∑ k : Fin d,
    (starRingEnd ℂ (a 0) * a k.castSucc - a (Fin.last d) * starRingEnd ℂ (a k.rev.succ)) * z ^ (k : ℕ)
  have hTP_eq : ∀ z : ℂ, TP z = starRingEnd ℂ (a 0) * P z - a (Fin.last d) * Pstar z := by
    intro z
    dsimp only [TP, P, Pstar]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_rev : (Fin.last d).rev = 0 := by ext; simp [Fin.rev]
    have hcast_rev : ∀ k : Fin d, k.castSucc.rev = k.rev.succ := by
      intro k; ext; simp [Fin.rev]; omega
    simp_rw [hlast_rev, hcast_rev, Fin.val_castSucc, Fin.val_last]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hkill : starRingEnd ℂ (a 0) * (a (Fin.last d) * z ^ d) -
        a (Fin.last d) * (starRingEnd ℂ (a 0) * z ^ d) = 0 := by ring
    symm
    calc
      (∑ i : Fin d, starRingEnd ℂ (a 0) * (a i.castSucc * z ^ (i : ℕ)) +
          starRingEnd ℂ (a 0) * (a (Fin.last d) * z ^ d)) -
        (∑ i : Fin d, a (Fin.last d) * (starRingEnd ℂ (a i.rev.succ) * z ^ (i : ℕ)) +
          a (Fin.last d) * (starRingEnd ℂ (a 0) * z ^ d))
        = (∑ i : Fin d, starRingEnd ℂ (a 0) * (a i.castSucc * z ^ (i : ℕ)) -
           ∑ i : Fin d, a (Fin.last d) * (starRingEnd ℂ (a i.rev.succ) * z ^ (i : ℕ))) +
          (starRingEnd ℂ (a 0) * (a (Fin.last d) * z ^ d) -
           a (Fin.last d) * (starRingEnd ℂ (a 0) * z ^ d)) := by ring
      _ = ∑ i : Fin d, (starRingEnd ℂ (a 0) * a i.castSucc -
            a (Fin.last d) * starRingEnd ℂ (a i.rev.succ)) * z ^ (i : ℕ) := by
          rw [hkill, add_zero, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
  have hPstar_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖Pstar z‖ = ‖P z‖ := by
    intro z hz
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
    have hz_conj : starRingEnd ℂ z = z⁻¹ := by
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have h_id : Pstar z = z ^ d * starRingEnd ℂ (P z) := by
      dsimp only [Pstar, P]
      rw [map_sum, Finset.mul_sum]
      refine (Fintype.sum_equiv Fin.revPerm _ _ ?_).symm
      intro k
      simp only [Fin.revPerm_apply, map_mul, map_pow, hz_conj]
      have hk : (k : ℕ) ≤ d := Nat.le_of_lt_succ k.2
      have hrev_val : (k.rev : ℕ) = d - (k : ℕ) := by simp [Fin.rev]
      rw [hrev_val]
      have hpow : z ^ d * (z⁻¹) ^ (k : ℕ) = z ^ (d - (k : ℕ)) := by
        rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hz_ne), ← pow_add,
          Nat.sub_add_cancel hk]
      calc
        z ^ d * (starRingEnd ℂ (a k) * (z⁻¹) ^ (k : ℕ))
          = starRingEnd ℂ (a k) * (z ^ d * (z⁻¹) ^ (k : ℕ)) := by ring
        _ = starRingEnd ℂ (a k) * z ^ (d - (k : ℕ)) := by rw [hpow]
        _ = starRingEnd ℂ (a k.rev.rev) * z ^ (d - (k : ℕ)) := by rw [Fin.rev_rev]
    rw [h_id, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj]
  have hsp_comp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsp_ne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hTP_cont : Continuous TP := continuous_poly_sum _
  rcases hsp_comp.exists_isMinOn hsp_ne hTP_cont.norm.continuousOn with ⟨z0, hz0_mem, hz0_min⟩
  have hz0_norm : ‖z0‖ = 1 := mem_sphere_zero_iff_norm.mp hz0_mem
  have hm_TP_pos : 0 < ‖TP z0‖ := norm_pos_iff.mpr (hTP z0 (le_of_eq hz0_norm))
  let F : ℝ → ℂ → ℂ := fun t z =>
    starRingEnd ℂ (a 0) * P z - ((1 - t : ℝ) : ℂ) * a (Fin.last d) * Pstar z
  have hgap : 0 < ‖a 0‖ - ‖a (Fin.last d)‖ := sub_pos.mpr hnorm
  have hsum_pos : 0 < ‖a 0‖ + ‖a (Fin.last d)‖ := by linarith [norm_nonneg (a (Fin.last d))]
  set m : ℝ := (‖a 0‖ - ‖a (Fin.last d)‖) / (‖a 0‖ + ‖a (Fin.last d)‖) * ‖TP z0‖
  have hm_pos : 0 < m := mul_pos (div_pos hgap hsum_pos) hm_TP_pos
  have hP_cont : Continuous P := continuous_poly_sum _
  have hPstar_cont : Continuous Pstar := continuous_poly_sum _
  have hP_diff : Differentiable ℂ P := fun z =>
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (differentiableAt_pow _)
  have hPstar_diff : Differentiable ℂ Pstar := fun z =>
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_const _).mul (differentiableAt_pow _)
  have hF_cont : Continuous (Function.uncurry F) := by
    dsimp only [Function.uncurry, F]
    refine (continuous_const.mul (hP_cont.comp continuous_snd)).sub ?_
    refine ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).mul
      (hPstar_cont.comp continuous_snd)
  have hF_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t) := fun t _ =>
    (hP_diff.const_mul _).sub (hPstar_diff.const_mul _)
  have hF0 : ∀ z : ℂ, ‖z‖ ≤ 1 → F 0 z ≠ 0 := by
    intro z hz
    have hEq : F 0 z = TP z := by
      dsimp only [F]; rw [hTP_eq z]; push_cast; ring
    rw [hEq]; exact hTP z hz
  have hFbdy : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → m ≤ ‖F t z‖ := by
    intro t ht z hz
    have hPs := hPstar_norm z hz
    have hTP_le : ‖TP z‖ ≤ (‖a 0‖ + ‖a (Fin.last d)‖) * ‖P z‖ := by
      rw [hTP_eq z]
      calc
        ‖starRingEnd ℂ (a 0) * P z - a (Fin.last d) * Pstar z‖
          ≤ ‖starRingEnd ℂ (a 0) * P z‖ + ‖a (Fin.last d) * Pstar z‖ := norm_sub_le _ _
        _ = ‖a 0‖ * ‖P z‖ + ‖a (Fin.last d)‖ * ‖P z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, hPs]
        _ = (‖a 0‖ + ‖a (Fin.last d)‖) * ‖P z‖ := by ring
    have hTP_ge : ‖TP z0‖ ≤ ‖TP z‖ := hz0_min (mem_sphere_zero_iff_norm.mpr hz)
    have h1mt_le : ‖((1 - t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hFt_ge : (‖a 0‖ - ‖a (Fin.last d)‖) * ‖P z‖ ≤ ‖F t z‖ := by
      dsimp only [F]
      have htri := norm_sub_norm_le (starRingEnd ℂ (a 0) * P z)
        (((1 - t : ℝ) : ℂ) * a (Fin.last d) * Pstar z)
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, hPs] at htri
      have hterm : ‖((1 - t : ℝ) : ℂ)‖ * ‖a (Fin.last d)‖ * ‖P z‖ ≤ ‖a (Fin.last d)‖ * ‖P z‖ := by
        have hnn : 0 ≤ ‖a (Fin.last d)‖ * ‖P z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith
      linarith
    have hPz_ge : ‖TP z0‖ / (‖a 0‖ + ‖a (Fin.last d)‖) ≤ ‖P z‖ :=
      (div_le_iff₀ hsum_pos).mpr (by linarith)
    calc
      m = (‖a 0‖ - ‖a (Fin.last d)‖) * (‖TP z0‖ / (‖a 0‖ + ‖a (Fin.last d)‖)) := by
        dsimp only [m]; ring
      _ ≤ (‖a 0‖ - ‖a (Fin.last d)‖) * ‖P z‖ := mul_le_mul_of_nonneg_left hPz_ge (le_of_lt hgap)
      _ ≤ ‖F t z‖ := hFt_ge
  have hall := zero_free_and_lower_bound_of_homotopy zero_lt_one hm_pos hF_cont hF_diff hF0 hFbdy
  intro z hz hPz0
  have hPz0' : P z = 0 := hPz0
  have h1 := hall 1 (right_mem_Icc.mpr zero_le_one) z hz
  have hF1 : F 1 z = starRingEnd ℂ (a 0) * P z := by
    dsimp only [F]; push_cast; ring
  rw [hF1, hPz0', mul_zero, norm_zero] at h1
  linarith

/-- Unrolled degree-1 Schur-Cohn criterion: `‖c1‖ < ‖c0‖ → ∀ ‖z‖ ≤ 1, c0 + c1*z ≠ 0`. -/
theorem schur_cohn_deg1 {c0 c1 : ℂ} (h : ‖c1‖ < ‖c0‖) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → c0 + c1 * z ≠ 0 := by
  intro z hz h0
  have heq : c0 = -(c1 * z) := eq_neg_of_add_eq_zero_left h0
  have hn : ‖c0‖ ≤ ‖c1‖ := by
    rw [heq, norm_neg, norm_mul]
    calc ‖c1‖ * ‖z‖ ≤ ‖c1‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = ‖c1‖ := mul_one _
  linarith

/-- Unrolled degree-2 Schur-Cohn criterion. -/
theorem schur_cohn_deg2 {c0 c1 c2 : ℂ}
    (h2 : ‖c2‖ < ‖c0‖)
    (h1 : ‖starRingEnd ℂ c0 * c1 - c2 * starRingEnd ℂ c1‖ <
          ‖starRingEnd ℂ c0 * c0 - c2 * starRingEnd ℂ c2‖) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → c0 + c1 * z + c2 * z ^ 2 ≠ 0 := by
  let a : Fin 3 → ℂ := ![c0, c1, c2]
  have hstep := schur_cohn_step a (by simpa [a] using h2) ?_
  · intro z hz
    have hsum := hstep z hz
    simpa [a, Fin.sum_univ_three, add_assoc] using hsum
  · intro z hz
    have h1z := schur_cohn_deg1 h1 z hz
    simpa [a, Fin.sum_univ_two, Fin.rev] using h1z

/-- Unrolled degree-3 Schur-Cohn criterion. -/
theorem schur_cohn_deg3 {c0 c1 c2 c3 : ℂ}
    (h3 : ‖c3‖ < ‖c0‖)
    (hrec : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (starRingEnd ℂ c0 * c0 - c3 * starRingEnd ℂ c3) +
      (starRingEnd ℂ c0 * c1 - c3 * starRingEnd ℂ c2) * z +
      (starRingEnd ℂ c0 * c2 - c3 * starRingEnd ℂ c1) * z ^ 2 ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 ≠ 0 := by
  let a : Fin 4 → ℂ := ![c0, c1, c2, c3]
  have hstep := schur_cohn_step a (by simpa [a] using h3) ?_
  · intro z hz
    have hsum := hstep z hz
    simpa [a, Fin.sum_univ_four, add_assoc] using hsum
  · intro z hz
    have hr := hrec z hz
    simpa [a, Fin.sum_univ_three, Fin.rev, add_assoc] using hr

/-- Unrolled degree-4 Schur-Cohn criterion. -/
theorem schur_cohn_deg4 {c0 c1 c2 c3 c4 : ℂ}
    (h4 : ‖c4‖ < ‖c0‖)
    (hrec : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (starRingEnd ℂ c0 * c0 - c4 * starRingEnd ℂ c4) +
      (starRingEnd ℂ c0 * c1 - c4 * starRingEnd ℂ c3) * z +
      (starRingEnd ℂ c0 * c2 - c4 * starRingEnd ℂ c2) * z ^ 2 +
      (starRingEnd ℂ c0 * c3 - c4 * starRingEnd ℂ c1) * z ^ 3 ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 ≠ 0 := by
  let a : Fin 5 → ℂ := ![c0, c1, c2, c3, c4]
  have hstep := schur_cohn_step a (by simpa [a] using h4) ?_
  · intro z hz
    have hsum := hstep z hz
    simpa [a, Fin.sum_univ_five, add_assoc] using hsum
  · intro z hz
    have hr := hrec z hz
    simpa [a, Fin.sum_univ_four, Fin.rev, add_assoc] using hr

/-- Unrolled degree-5 Schur-Cohn criterion. -/
theorem schur_cohn_deg5 {c0 c1 c2 c3 c4 c5 : ℂ}
    (h5 : ‖c5‖ < ‖c0‖)
    (hrec : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (starRingEnd ℂ c0 * c0 - c5 * starRingEnd ℂ c5) +
      (starRingEnd ℂ c0 * c1 - c5 * starRingEnd ℂ c4) * z +
      (starRingEnd ℂ c0 * c2 - c5 * starRingEnd ℂ c3) * z ^ 2 +
      (starRingEnd ℂ c0 * c3 - c5 * starRingEnd ℂ c2) * z ^ 3 +
      (starRingEnd ℂ c0 * c4 - c5 * starRingEnd ℂ c1) * z ^ 4 ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 ≠ 0 := by
  let a : Fin 6 → ℂ := ![c0, c1, c2, c3, c4, c5]
  have hstep := schur_cohn_step a (by simpa [a] using h5) ?_
  · intro z hz
    have hsum := hstep z hz
    simpa [a, Fin.sum_univ_six, add_assoc] using hsum
  · intro z hz
    have hr := hrec z hz
    simpa [a, Fin.sum_univ_five, Fin.rev, add_assoc] using hr

/-- Unrolled degree-6 Schur-Cohn criterion (for Stage 1b `G_8`). -/
theorem schur_cohn_deg6 {c0 c1 c2 c3 c4 c5 c6 : ℂ}
    (h6 : ‖c6‖ < ‖c0‖)
    (hrec : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (starRingEnd ℂ c0 * c0 - c6 * starRingEnd ℂ c6) +
      (starRingEnd ℂ c0 * c1 - c6 * starRingEnd ℂ c5) * z +
      (starRingEnd ℂ c0 * c2 - c6 * starRingEnd ℂ c4) * z ^ 2 +
      (starRingEnd ℂ c0 * c3 - c6 * starRingEnd ℂ c3) * z ^ 3 +
      (starRingEnd ℂ c0 * c4 - c6 * starRingEnd ℂ c2) * z ^ 4 +
      (starRingEnd ℂ c0 * c5 - c6 * starRingEnd ℂ c1) * z ^ 5 ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ 1 →
      c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5 + c6 * z ^ 6 ≠ 0 := by
  let a : Fin 7 → ℂ := ![c0, c1, c2, c3, c4, c5, c6]
  have hstep := schur_cohn_step a (by simpa [a] using h6) ?_
  · intro z hz
    have hsum := hstep z hz
    simpa [a, Fin.sum_univ_seven, add_assoc] using hsum
  · intro z hz
    have hr := hrec z hz
    simpa [a, Fin.sum_univ_six, Fin.rev, add_assoc] using hr

/-- **Pure-Algebra Unit-Circle Arc Chord Bound (ZERO trigonometry!)**:
    For three points `u, u1, u2` on the first-quadrant unit circle (`‖u‖ = ‖u1‖ = ‖u2‖ = 1`,
    `x2 ≤ x ≤ x1`, `y1 ≤ y ≤ y2`) with chord length `‖u2 - u1‖ ≤ 1`,
    we have `min(‖u - u1‖, ‖u - u2‖) ≤ (53 / 100) * ‖u2 - u1‖`! -/
theorem unit_circle_arc_chord_bound {u u1 u2 : ℂ}
    (hu : ‖u‖ = 1) (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1)
    (hx1 : u2.re ≤ u.re) (hx2 : u.re ≤ u1.re)
    (hy1 : u1.im ≤ u.im) (hy2 : u.im ≤ u2.im)
    (hchord : ‖u2 - u1‖ ≤ 1) :
    ‖u - u1‖ ≤ (53 / 100 : ℝ) * ‖u2 - u1‖ ∨ ‖u - u2‖ ≤ (53 / 100 : ℝ) * ‖u2 - u1‖ := by
  set x := u.re; set y := u.im
  set x1 := u1.re; set y1 := u1.im
  set x2 := u2.re; set y2 := u2.im
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u; rw [hu, Complex.normSq_apply] at this; linarith
  have hsq1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u1; rw [hu1, Complex.normSq_apply] at this; linarith
  have hsq2 : x2 ^ 2 + y2 ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u2; rw [hu2, Complex.normSq_apply] at this; linarith
  set dsq : ℝ := (x2 - x1) ^ 2 + (y2 - y1) ^ 2
  have hdsq_eq : dsq = ‖u2 - u1‖ ^ 2 := by
    have := Complex.normSq_eq_norm_sq (u2 - u1)
    rw [Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.sub_im] at this
    linarith
  have hdsq_le : dsq ≤ 1 := by
    rw [hdsq_eq]; nlinarith [norm_nonneg (u2 - u1)]
  set mx : ℝ := (x1 + x2) / 2
  set my : ℝ := (y1 + y2) / 2
  set M2 : ℝ := mx ^ 2 + my ^ 2
  have hm2 : M2 = 1 - dsq / 4 := by
    dsimp only [M2, mx, my, dsq]
    linear_combination (hsq1 + hsq2) / 2
  have hm2_pos : 0 < M2 := by linarith
  have hM2_ne : M2 ≠ 0 := ne_of_gt hm2_pos
  have hdot_m : M2 ≤ x * mx + y * my := by
    have hx_le : (x - x1) * (x - x2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hy_le : (y - y1) * (y - y2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hid : 2 * (x * mx + y * my - M2) =
        -((x - x1) * (x - x2) + (y - y1) * (y - y2)) + (x ^ 2 + y ^ 2 - 1) +
        (1 - (x1 ^ 2 + y1 ^ 2)) / 2 + (1 - (x2 ^ 2 + y2 ^ 2)) / 2 := by
      dsimp only [mx, my, M2]; ring
    linarith [hid, hsq, hsq1, hsq2]
  set α : ℝ := (x * mx + y * my) / M2
  set β : ℝ := (-x * my + y * mx) / M2
  set γ : ℝ := (-x2 * my + y2 * mx) / M2
  have hα_ge : 1 ≤ α := (one_le_div hm2_pos).mpr hdot_m
  have hdot2 : x2 * mx + y2 * my = M2 := by
    dsimp only [mx, my, M2]
    linear_combination (hsq2 - hsq1) / 4
  have hαβ : (α ^ 2 + β ^ 2) * M2 = 1 := by
    have hnum : (x * mx + y * my) ^ 2 + (-x * my + y * mx) ^ 2 = M2 := by
      calc (x * mx + y * my) ^ 2 + (-x * my + y * mx) ^ 2
          = (x ^ 2 + y ^ 2) * (mx ^ 2 + my ^ 2) := by ring
        _ = 1 * M2 := by rw [hsq]
        _ = M2 := one_mul M2
    dsimp only [α, β]
    rw [div_pow, div_pow, ← add_div, hnum]
    field_simp [hM2_ne]
  have h1γ : (1 + γ ^ 2) * M2 = 1 := by
    have hnum : M2 ^ 2 + (-x2 * my + y2 * mx) ^ 2 = M2 := by
      calc M2 ^ 2 + (-x2 * my + y2 * mx) ^ 2
          = (x2 * mx + y2 * my) ^ 2 + (-x2 * my + y2 * mx) ^ 2 := by rw [hdot2]
        _ = (x2 ^ 2 + y2 ^ 2) * (mx ^ 2 + my ^ 2) := by ring
        _ = 1 * M2 := by rw [hsq2]
        _ = M2 := one_mul M2
    dsimp only [γ]
    rw [div_pow, one_add_div (pow_ne_zero 2 hM2_ne), hnum]
    field_simp [hM2_ne]
  have h1eq : α ^ 2 + β ^ 2 = 1 + γ ^ 2 := mul_right_cancel₀ hM2_ne (by linarith)
  have hβ2_le : β ^ 2 ≤ γ ^ 2 := by nlinarith
  have hdot_u2 : x * x2 + y * y2 = (α + β * γ) * M2 := by
    have hnum : (x * x2 + y * y2) * M2 =
        (x * mx + y * my) * M2 + (-x * my + y * mx) * (-x2 * my + y2 * mx) := by
      calc (x * x2 + y * y2) * M2
          = (x * mx + y * my) * (x2 * mx + y2 * my) + (-x * my + y * mx) * (-x2 * my + y2 * mx) := by
            dsimp only [M2]; ring
        _ = (x * mx + y * my) * M2 + (-x * my + y * mx) * (-x2 * my + y2 * mx) := by rw [hdot2]
    have hmul : (α + β * γ) * M2 =
        ((x * mx + y * my) * M2 + (-x * my + y * mx) * (-x2 * my + y2 * mx)) / M2 := by
      dsimp only [α, β, γ]; field_simp [hM2_ne]
    rw [hmul, ← hnum, mul_div_cancel_right₀ _ hM2_ne]
  have hdot_u1 : x * x1 + y * y1 = (α - β * γ) * M2 := by
    have hsum : (x * x1 + y * y1) + (x * x2 + y * y2) = 2 * α * M2 := by
      dsimp only [α, mx, my]; field_simp [hM2_ne]; ring
    linarith
  have hmax_sq : 1 + γ ^ 2 ≤ (α + |β * γ|) ^ 2 := by
    rw [abs_mul]
    have hβ_le : |β| ≤ |γ| := sq_le_sq.mp hβ2_le
    have hnn_b : 0 ≤ |β| := abs_nonneg β
    have hnn_g : 0 ≤ |γ| := abs_nonneg γ
    have hb2 : |β| ^ 2 = β ^ 2 := sq_abs β
    have hg2 : |γ| ^ 2 = γ ^ 2 := sq_abs γ
    have hdiff : (α + |β| * |γ|) ^ 2 - (1 + γ ^ 2) =
        2 * α * (|β| * |γ|) + (|β| * |γ|) ^ 2 - |β| ^ 2 := by
      have : α ^ 2 - (1 + γ ^ 2) = -(|β| ^ 2) := by linarith [h1eq, hb2]
      linarith [show (α + |β| * |γ|) ^ 2 = α ^ 2 + 2 * α * (|β| * |γ|) + (|β| * |γ|) ^ 2 by ring]
    have h1 : |β| ^ 2 ≤ |β| * |γ| := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hβ_le hnn_b
    have h2 : |β| * |γ| ≤ α * (|β| * |γ|) := le_mul_of_one_le_left (mul_nonneg hnn_b hnn_g) hα_ge
    nlinarith only [hdiff, h1, h2, sq_nonneg (|β| * |γ|)]
  have hdsq_nn : 0 ≤ dsq := by dsimp only [dsq]; positivity
  have hRHS_le : (1 - (53 / 100 : ℝ) ^ 2 / 2 * dsq) ^ 2 ≤ M2 := by
    nlinarith only [hm2, hdsq_nn, hdsq_le]
  have hpos_L : 0 ≤ (α + |β * γ|) * M2 :=
    mul_nonneg (by linarith [abs_nonneg (β * γ)]) (le_of_lt hm2_pos)
  have hpos_R : 0 ≤ 1 - (53 / 100 : ℝ) ^ 2 / 2 * dsq := by nlinarith only [hdsq_nn, hdsq_le]
  have hlin : 1 - (53 / 100 : ℝ) ^ 2 / 2 * dsq ≤ (α + |β * γ|) * M2 := by
    have hsq_ge : M2 ≤ ((α + |β * γ|) * M2) ^ 2 := by
      calc M2 = 1 * M2 := (one_mul M2).symm
        _ = ((1 + γ ^ 2) * M2) * M2 := by rw [h1γ]
        _ = (1 + γ ^ 2) * M2 ^ 2 := by ring
        _ ≤ (α + |β * γ|) ^ 2 * M2 ^ 2 := mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg M2)
        _ = ((α + |β * γ|) * M2) ^ 2 := by ring
    nlinarith only [hRHS_le, hsq_ge, hpos_L, hpos_R]
  have hnorm1 : ‖u - u1‖ ^ 2 = 2 - 2 * (x * x1 + y * y1) := by
    have := Complex.normSq_eq_norm_sq (u - u1)
    rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this
    linear_combination -this + hsq + hsq1
  have hnorm2 : ‖u - u2‖ ^ 2 = 2 - 2 * (x * x2 + y * y2) := by
    have := Complex.normSq_eq_norm_sq (u - u2)
    rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this
    linear_combination -this + hsq + hsq2
  by_cases hsign : 0 ≤ β * γ
  · right
    rw [abs_of_nonneg hsign] at hlin
    have hsq2_le : ‖u - u2‖ ^ 2 ≤ ((53 / 100 : ℝ) * ‖u2 - u1‖) ^ 2 := by
      rw [mul_pow, ← hdsq_eq, hnorm2, hdot_u2]; linarith only [hlin]
    nlinarith only [hsq2_le, norm_nonneg (u - u2), norm_nonneg (u2 - u1)]
  · left
    push Not at hsign
    rw [abs_of_neg hsign] at hlin
    have hsq1_le : ‖u - u1‖ ^ 2 ≤ ((53 / 100 : ℝ) * ‖u2 - u1‖) ^ 2 := by
      rw [mul_pow, ← hdsq_eq, hnorm1, hdot_u1]; linarith only [hlin]
    nlinarith only [hsq1_le, norm_nonneg (u - u1), norm_nonneg (u2 - u1)]

/-- Recursive adjacency predicate for a chain of first-quadrant unit-circle points. -/
def ArcChain : List ℂ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a.im ≤ b.im ∧ ‖b - a‖ ≤ 1 ∧ ArcChain (b :: t)

/-- **First-Quadrant List Covering Lemma (ZERO trigonometry!)**:
    Every first-quadrant unit-circle point `u` lies within `(53/100) * max_adj_chord` of some
    point in a valid monotone unit-circle chain `L` spanning `p0.im ≤ u.im ≤ pEnd.im`. -/
theorem unit_circle_q1_list_cover :
    ∀ (L : List ℂ),
      (∀ p ∈ L, ‖p‖ = 1 ∧ 0 ≤ p.re ∧ 0 ≤ p.im) →
      ∀ (u : ℂ), ‖u‖ = 1 → 0 ≤ u.re → 0 ≤ u.im →
      ∀ (p0 pEnd : ℂ), L.head? = some p0 → L.getLast? = some pEnd →
      p0.im ≤ u.im → u.im ≤ pEnd.im →
      ArcChain L →
      ∃ i : Fin L.length,
        ‖u - L[i]‖ ≤ (53 / 100 : ℝ) *
          max (if h : i.1 + 1 < L.length then ‖L[i.1 + 1] - L[i]‖ else 0)
              (if h : 0 < i.1 then ‖L[i] - L[i.1 - 1]‖ else 0) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ _ h; simp at h
  | cons a rest ih =>
    intro hL u hu hure huim p0 pEnd hhead hlast hy0 hyEnd hchain
    cases rest with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      have hy_eq : u.im = a.im := le_antisymm hyEnd hy0
      have ha_prop := hL a (by simp)
      have hx_sq : u.re ^ 2 = a.re ^ 2 := by
        have h1 := Complex.normSq_eq_norm_sq u; rw [hu, Complex.normSq_apply] at h1
        have h2 := Complex.normSq_eq_norm_sq a; rw [ha_prop.1, Complex.normSq_apply] at h2
        nlinarith [hy_eq]
      have hx_eq : u.re = a.re := by nlinarith [hure, ha_prop.2.1]
      have hua : u = a := Complex.ext hx_eq hy_eq
      refine ⟨⟨0, by simp⟩, ?_⟩
      simp [hua]
    | cons b tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rcases hchain with ⟨hab_im, hab_ch, hchain_rest⟩
      by_cases hle : u.im ≤ b.im
      · have ha_prop := hL a (by simp)
        have hb_prop := hL b (by simp)
        have hx_le : b.re ≤ u.re ∧ u.re ≤ a.re := by
          have h1 := Complex.normSq_eq_norm_sq u; rw [hu, Complex.normSq_apply] at h1
          have h2 := Complex.normSq_eq_norm_sq a; rw [ha_prop.1, Complex.normSq_apply] at h2
          have h3 := Complex.normSq_eq_norm_sq b; rw [hb_prop.1, Complex.normSq_apply] at h3
          constructor <;> nlinarith [hure, huim, ha_prop.2.1, ha_prop.2.2, hb_prop.2.1, hb_prop.2.2]
        rcases unit_circle_arc_chord_bound hu ha_prop.1 hb_prop.1 hx_le.1 hx_le.2 hy0 hle hab_ch with h1 | h2
        · refine ⟨⟨0, by simp⟩, ?_⟩
          have hmax : ‖b - a‖ ≤ max ‖b - a‖ 0 := le_max_left _ _
          simpa using h1.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
        · refine ⟨⟨1, by simp⟩, ?_⟩
          have hmax : ‖b - a‖ ≤ max (if h : 2 < (a :: b :: tail).length then
              ‖(a :: b :: tail)[2] - b‖ else 0) ‖b - a‖ := le_max_right _ _
          simpa using h2.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
      · push Not at hle
        have hlast' : (b :: tail).getLast? = some pEnd := by simpa using hlast
        rcases ih (fun p hp => hL p (List.mem_cons_of_mem a hp)) u hu hure huim b pEnd rfl hlast'
          (le_of_lt hle) hyEnd hchain_rest with ⟨⟨idx, hidx⟩, hbound⟩
        refine ⟨⟨idx + 1, Nat.succ_lt_succ hidx⟩, ?_⟩
        refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        apply max_le_max
        · by_cases hlt : idx + 1 < (b :: tail).length <;> simp
        · by_cases hpos : 0 < idx
          · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, rfl⟩
            simp
          · have h0 : idx = 0 := by omega
            subst h0; simp

/-- **Full Unit-Circle 4-Quadrant Reduction (ZERO trigonometry!)**:
    Every `u : ℂ` with `‖u‖ = 1` equals `q * w` for some `q ∈ {1, I, -1, -I}` and
    some first-quadrant point `w` with `‖w‖ = 1, 0 ≤ w.re, 0 ≤ w.im`! -/
theorem unit_circle_quadrant_decomp {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ (q w : ℂ), (q = 1 ∨ q = Complex.I ∨ q = -1 ∨ q = -Complex.I) ∧
      u = q * w ∧ ‖w‖ = 1 ∧ 0 ≤ w.re ∧ 0 ≤ w.im := by
  by_cases hx : 0 ≤ u.re
  · by_cases hy : 0 ≤ u.im
    · exact ⟨1, u, Or.inl rfl, by ring, hu, hx, hy⟩
    · refine ⟨-Complex.I, Complex.I * u, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_⟩
      · calc u = (-Complex.I * Complex.I) * u := by simp
          _ = -Complex.I * (Complex.I * u) := by ring
      · rw [norm_mul, Complex.norm_I, hu, one_mul]
      · simp only [Complex.mul_re, Complex.I_re, Complex.I_im]; linarith
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im]; linarith
  · by_cases hy : 0 ≤ u.im
    · refine ⟨Complex.I, -Complex.I * u, Or.inr (Or.inl rfl), ?_, ?_, ?_, ?_⟩
      · calc u = (Complex.I * -Complex.I) * u := by simp
          _ = Complex.I * (-Complex.I * u) := by ring
      · rw [norm_mul, norm_neg, Complex.norm_I, hu, one_mul]
      · simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; linarith
      · simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; linarith
    · refine ⟨-1, -u, Or.inr (Or.inr (Or.inl rfl)), by ring, by rw [norm_neg, hu], ?_, ?_⟩
      · simp only [Complex.neg_re]; linarith
      · simp only [Complex.neg_im]; linarith

/-- **Exact Curvature-Aware Zero-Trig Arc Lower Bound for Degree-`≤ 6` Polynomials**:
    Let `P(u) = c0 + c1 u + c2 u^2 + c3 u^3 + c4 u^4 + c5 u^5 + c6 u^6`, `u0` and `u` on `‖·‖ = 1`
    with `‖u - u0‖ ≤ d`, and `dir : ℂ` with `‖dir‖ ≤ 1`.
    Writing `u = u0 * (c + i s)` where `1 - c = s^2/2 + (1-c)^2/2`, `|s| ≤ d`, `0 ≤ 1 - c ≤ d^2/2`,
    we obtain the exact sharp curvature-aware bound:
      `Re(dir * P(u)) ≥ Re(dir * P(u0)) - |Im(dir * u0 * P'(u0))| * d`
      `  - max(0, Re(dir * u0 * P'(u0)) + Re(dir * u0^2 * P''(u0))) * (d^2 / 2)`
      `  - ‖P'(u0)‖ * (d^4 / 8) - ‖P''(u0)‖ * (d^3 / 2 + d^4 / 8) - L3 * (d^3 / 6)`
    where `L3 = 6‖c3‖ + 24‖c4‖ + 60‖c5‖ + 120‖c6‖`! -/
theorem poly6_arc_tangent_lower_bound
    (c0 c1 c2 c3 c4 c5 c6 dir u0 u : ℂ) {d : ℝ}
    (hu0 : ‖u0‖ = 1) (hu : ‖u‖ = 1) (hdir : ‖dir‖ ≤ 1)
    (hd : ‖u - u0‖ ≤ d) (hd_nn : 0 ≤ d) :
    let P := c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6
    let P0 := c0 + c1 * u0 + c2 * u0 ^ 2 + c3 * u0 ^ 3 + c4 * u0 ^ 4 + c5 * u0 ^ 5 + c6 * u0 ^ 6
    let d1 := c1 + 2 * c2 * u0 + 3 * c3 * u0 ^ 2 + 4 * c4 * u0 ^ 3 + 5 * c5 * u0 ^ 4 + 6 * c6 * u0 ^ 5
    let d2 := 2 * c2 + 6 * c3 * u0 + 12 * c4 * u0 ^ 2 + 20 * c5 * u0 ^ 3 + 30 * c6 * u0 ^ 4
    let L3 := 6 * ‖c3‖ + 24 * ‖c4‖ + 60 * ‖c5‖ + 120 * ‖c6‖
    let z1 := dir * u0 * d1
    let z2 := dir * u0 ^ 2 * d2
    (dir * P).re ≥ (dir * P0).re
      - |z1.im| * d
      - max 0 (z1.re + z2.re) * (d ^ 2 / 2)
      - ‖d1‖ * (d ^ 4 / 8)
      - ‖d2‖ * (d ^ 3 / 2 + d ^ 4 / 8)
      - L3 * (d ^ 3 / 6) := by
  intro P P0 d1 d2 L3 z1 z2
  set h : ℂ := u - u0
  have hu_eq : u = u0 + h := by dsimp only [h]; ring
  -- Exact finite Taylor expansion of degree-6 polynomial at u0!
  set R3 : ℂ := h ^ 3 * (c3 + c4 * (4 * u0 + h) +
      c5 * (10 * u0 ^ 2 + 5 * u0 * h + h ^ 2) +
      c6 * (20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3))
  have hTaylor : P = P0 + d1 * h + (1 / 2 : ℂ) * d2 * h ^ 2 + R3 := by
    dsimp only [P, P0, d1, d2, R3]; rw [hu_eq]; ring
  -- Bound ‖R3‖ ≤ (L3 / 6) * d^3 using ‖u0‖ = 1, ‖u‖ = 1 (note: 4*u0 + h = 3*u0 + u, etc.)!
  have hR3_bound : ‖R3‖ ≤ L3 * (d ^ 3 / 6) := by
    have h4 : ‖4 * u0 + h‖ ≤ 4 := by
      have : 4 * u0 + h = 3 * u0 + u := by dsimp only [h]; ring
      rw [this]
      calc ‖3 * u0 + u‖ ≤ ‖3 * u0‖ + ‖u‖ := norm_add_le _ _
        _ = 3 * ‖u0‖ + ‖u‖ := by rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        _ = 4 := by rw [hu0, hu]; norm_num
    have h5 : ‖10 * u0 ^ 2 + 5 * u0 * h + h ^ 2‖ ≤ 10 := by
      have : 10 * u0 ^ 2 + 5 * u0 * h + h ^ 2 = 6 * u0 ^ 2 + 3 * u0 * u + u ^ 2 := by
        dsimp only [h]; ring
      rw [this]
      calc ‖6 * u0 ^ 2 + 3 * u0 * u + u ^ 2‖
          ≤ ‖6 * u0 ^ 2 + 3 * u0 * u‖ + ‖u ^ 2‖ := norm_add_le _ _
        _ ≤ ‖6 * u0 ^ 2‖ + ‖3 * u0 * u‖ + ‖u ^ 2‖ := by linarith [norm_add_le (6 * u0 ^ 2) (3 * u0 * u)]
        _ = 6 * ‖u0‖ ^ 2 + 3 * ‖u0‖ * ‖u‖ + ‖u‖ ^ 2 := by
          simp only [norm_mul, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num, show ‖(3 : ℂ)‖ = 3 by norm_num]
        _ = 10 := by rw [hu0, hu]; norm_num
    have h6 : ‖20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3‖ ≤ 20 := by
      have : 20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3 =
          10 * u0 ^ 3 + 6 * u0 ^ 2 * u + 3 * u0 * u ^ 2 + u ^ 3 := by dsimp only [h]; ring
      rw [this]
      calc ‖10 * u0 ^ 3 + 6 * u0 ^ 2 * u + 3 * u0 * u ^ 2 + u ^ 3‖
          ≤ ‖10 * u0 ^ 3 + 6 * u0 ^ 2 * u + 3 * u0 * u ^ 2‖ + ‖u ^ 3‖ := norm_add_le _ _
        _ ≤ ‖10 * u0 ^ 3 + 6 * u0 ^ 2 * u‖ + ‖3 * u0 * u ^ 2‖ + ‖u ^ 3‖ := by
          linarith [norm_add_le (10 * u0 ^ 3 + 6 * u0 ^ 2 * u) (3 * u0 * u ^ 2)]
        _ ≤ ‖10 * u0 ^ 3‖ + ‖6 * u0 ^ 2 * u‖ + ‖3 * u0 * u ^ 2‖ + ‖u ^ 3‖ := by
          linarith [norm_add_le (10 * u0 ^ 3) (6 * u0 ^ 2 * u)]
        _ = 10 * ‖u0‖ ^ 3 + 6 * ‖u0‖ ^ 2 * ‖u‖ + 3 * ‖u0‖ * ‖u‖ ^ 2 + ‖u‖ ^ 3 := by
          simp only [norm_mul, norm_pow, show ‖(10 : ℂ)‖ = 10 by norm_num,
            show ‖(6 : ℂ)‖ = 6 by norm_num, show ‖(3 : ℂ)‖ = 3 by norm_num]
        _ = 20 := by rw [hu0, hu]; norm_num
    have hinner : ‖c3 + c4 * (4 * u0 + h) + c5 * (10 * u0 ^ 2 + 5 * u0 * h + h ^ 2) +
        c6 * (20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3)‖ ≤ L3 / 6 := by
      have hL3 : L3 / 6 = ‖c3‖ + 4 * ‖c4‖ + 10 * ‖c5‖ + 20 * ‖c6‖ := by dsimp only [L3]; ring
      rw [hL3]
      have h1 := norm_add_le (c3 + c4 * (4 * u0 + h) + c5 * (10 * u0 ^ 2 + 5 * u0 * h + h ^ 2))
        (c6 * (20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3))
      have h2 := norm_add_le (c3 + c4 * (4 * u0 + h)) (c5 * (10 * u0 ^ 2 + 5 * u0 * h + h ^ 2))
      have h3 := norm_add_le c3 (c4 * (4 * u0 + h))
      simp only [norm_mul] at h1 h2 h3
      nlinarith [norm_nonneg c4, norm_nonneg c5, norm_nonneg c6]
    have hh3 : ‖h‖ ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ (norm_nonneg h) hd 3
    dsimp only [R3]
    rw [norm_mul, norm_pow]
    have hL3_nn : 0 ≤ L3 / 6 := by dsimp only [L3]; positivity
    calc ‖h‖ ^ 3 * ‖c3 + c4 * (4 * u0 + h) + c5 * (10 * u0 ^ 2 + 5 * u0 * h + h ^ 2) +
            c6 * (20 * u0 ^ 3 + 15 * u0 ^ 2 * h + 6 * u0 * h ^ 2 + h ^ 3)‖
        ≤ d ^ 3 * (L3 / 6) := mul_le_mul hh3 hinner (norm_nonneg _) (pow_nonneg hd_nn 3)
      _ = L3 * (d ^ 3 / 6) := by ring
  -- Write w = u * conj(u0) = c + i s, so ‖w‖ = 1 and h = u0 * (w - 1) = u0 * (-(1-c) + i s)!
  set w : ℂ := u * starRingEnd ℂ u0
  set c : ℝ := w.re
  set s : ℝ := w.im
  set e : ℝ := 1 - c
  have hw_norm : ‖w‖ = 1 := by rw [norm_mul, hu, Complex.norm_conj, hu0, mul_one]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w; rw [hw_norm, Complex.normSq_apply] at this; linarith
  have he_id : e = s ^ 2 / 2 + e ^ 2 / 2 := by dsimp only [e]; linarith [hcs]
  have hh_w : h = u0 * (w - 1) := by
    have hu0_mul : u0 * starRingEnd ℂ u0 = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu0]; norm_num
    dsimp only [h, w]
    calc u - u0 = u * (u0 * starRingEnd ℂ u0) - u0 := by rw [hu0_mul, mul_one]
      _ = u0 * (u * starRingEnd ℂ u0 - 1) := by ring
  have hw1_norm : ‖w - 1‖ = ‖h‖ := by
    rw [hh_w, norm_mul, hu0, one_mul]
  have hwm1_sq : e ^ 2 + s ^ 2 = ‖h‖ ^ 2 := by
    have := Complex.normSq_eq_norm_sq (w - 1)
    rw [hw1_norm, Complex.normSq_apply] at this
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at this
    dsimp only [e, c, s]; linarith
  have h2e : 2 * e = ‖h‖ ^ 2 := by linarith [he_id, hwm1_sq]
  have he_nn : 0 ≤ e := by nlinarith [sq_nonneg ‖h‖]
  have he_le : e ≤ d ^ 2 / 2 := by nlinarith [norm_nonneg h]
  have hs_le : |s| ≤ d := by
    have hs2 : s ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg e, norm_nonneg h]
    exact abs_le_of_sq_le_sq hs2 hd_nn
  have hs2_le : s ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg e, norm_nonneg h]
  -- Decompose (w - 1) and (w - 1)^2 into exact algebraic pieces!
  have hw1_eq : w - 1 = ((-e : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [e, c, s]
  have hterm1 : (dir * (d1 * h)).re =
      -s * z1.im - (s ^ 2 / 2) * z1.re - (e ^ 2 / 2) * z1.re := by
    have hmul : dir * (d1 * h) = z1 * (w - 1) := by rw [hh_w]; dsimp only [z1]; ring
    rw [hmul, hw1_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linear_combination -z1.re * he_id
  have hterm2 : (dir * ((1 / 2 : ℂ) * d2 * h ^ 2)).re =
      -(s ^ 2 / 2) * z2.re + (e ^ 2 / 2) * z2.re + (e * s) * z2.im := by
    have hmul : dir * ((1 / 2 : ℂ) * d2 * h ^ 2) = (1 / 2 : ℂ) * z2 * (w - 1) ^ 2 := by
      rw [hh_w]; dsimp only [z2]; ring
    rw [hmul, hw1_eq]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
    ring
  -- Bound each piece cleanly!
  have hz1_norm : ‖z1‖ ≤ ‖d1‖ := by
    dsimp only [z1]; rw [norm_mul, norm_mul, hu0, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg d1) hdir
  have hz2_norm : ‖z2‖ ≤ ‖d2‖ := by
    dsimp only [z2]; rw [norm_mul, norm_mul, norm_pow, hu0, one_pow, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg d2) hdir
  have hz1_re_le : |z1.re| ≤ ‖d1‖ := (Complex.abs_re_le_norm z1).trans hz1_norm
  have hz2_re_le : |z2.re| ≤ ‖d2‖ := (Complex.abs_re_le_norm z2).trans hz2_norm
  have hz2_im_le : |z2.im| ≤ ‖d2‖ := (Complex.abs_im_le_norm z2).trans hz2_norm
  have hb_s : -(|z1.im| * d) ≤ -s * z1.im := by
    have : |s * z1.im| ≤ |z1.im| * d := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)
    linarith [(abs_le.mp this).2]
  have hb_s2 : -(max 0 (z1.re + z2.re) * (d ^ 2 / 2)) ≤ -(s ^ 2 / 2) * (z1.re + z2.re) := by
    have h1 : z1.re + z2.re ≤ max 0 (z1.re + z2.re) := le_max_right _ _
    have h2 : 0 ≤ max 0 (z1.re + z2.re) := le_max_left _ _
    have h3 : (s ^ 2 / 2) * (z1.re + z2.re) ≤ (s ^ 2 / 2) * max 0 (z1.re + z2.re) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (s ^ 2 / 2) * max 0 (z1.re + z2.re) ≤ (d ^ 2 / 2) * max 0 (z1.re + z2.re) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  have he2_le : e ^ 2 / 2 ≤ d ^ 4 / 8 := by nlinarith
  have hes_le : e * |s| ≤ d ^ 3 / 2 := by
    calc e * |s| ≤ (d ^ 2 / 2) * d := mul_le_mul he_le hs_le (abs_nonneg s) (by positivity)
      _ = d ^ 3 / 2 := by ring
  have hb_e2z1 : -(‖d1‖ * (d ^ 4 / 8)) ≤ -(e ^ 2 / 2) * z1.re := by
    have : (e ^ 2 / 2) * z1.re ≤ (d ^ 4 / 8) * ‖d1‖ := by
      calc (e ^ 2 / 2) * z1.re ≤ (e ^ 2 / 2) * |z1.re| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (d ^ 4 / 8) * ‖d1‖ := mul_le_mul he2_le hz1_re_le (abs_nonneg _) (by positivity)
    linarith
  have hb_e2z2 : -(‖d2‖ * (d ^ 4 / 8)) ≤ (e ^ 2 / 2) * z2.re := by
    have : (e ^ 2 / 2) * (-z2.re) ≤ (d ^ 4 / 8) * ‖d2‖ := by
      calc (e ^ 2 / 2) * (-z2.re) ≤ (e ^ 2 / 2) * |z2.re| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
        _ ≤ (d ^ 4 / 8) * ‖d2‖ := mul_le_mul he2_le hz2_re_le (abs_nonneg _) (by positivity)
    linarith
  have hb_esz2 : -(‖d2‖ * (d ^ 3 / 2)) ≤ (e * s) * z2.im := by
    have : |e * s * z2.im| ≤ (d ^ 3 / 2) * ‖d2‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
      exact mul_le_mul hes_le hz2_im_le (abs_nonneg _) (by positivity)
    linarith [(abs_le.mp this).1]
  have hb_R3 : -(L3 * (d ^ 3 / 6)) ≤ (dir * R3).re := by
    have : ‖dir * R3‖ ≤ L3 * (d ^ 3 / 6) := by
      rw [norm_mul]
      calc ‖dir‖ * ‖R3‖ ≤ 1 * ‖R3‖ := mul_le_mul_of_nonneg_right hdir (norm_nonneg R3)
        _ = ‖R3‖ := one_mul _
        _ ≤ L3 * (d ^ 3 / 6) := hR3_bound
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (dir * R3)).trans this)).1
    linarith
  have hsplit : (dir * P).re = (dir * P0).re + (dir * (d1 * h)).re +
      (dir * ((1 / 2 : ℂ) * d2 * h ^ 2)).re + (dir * R3).re := by
    rw [hTaylor]
    have : dir * (P0 + d1 * h + 1 / 2 * d2 * h ^ 2 + R3) =
        dir * P0 + dir * (d1 * h) + dir * (1 / 2 * d2 * h ^ 2) + dir * R3 := by ring
    rw [this]
    simp only [Complex.add_re]
  rw [hsplit, hterm1, hterm2]
  linarith

end DualSmale
