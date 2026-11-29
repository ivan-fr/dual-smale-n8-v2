/-
  DualSmale/PolynomialBridge.lean

  General all-degree (n >= 2) Mathlib4 polynomial factorization bridge connecting
  arbitrary complex polynomials `P : ℂ[X]` satisfying `P.natDegree = n`, `P.eval 0 = 0`,
  and `(derivative P).eval 0 = 1` directly to the inverse-critical-point representation
  `polyFromInvCrits n w` via the Fundamental Theorem of Algebra (`Complex.isAlgClosed`),
  together with the exact extremal identity for coinciding critical points and the
  end-to-end degree-8 polynomial theorems:
    - `DualSmale.exists_invCrits_representation` (all `n ≥ 2`)
    - `DualSmale.dual_smale_degree_8_polynomial` (literal `Polynomial ℂ`, `1/8 ≤ ‖P(ζ)/ζ‖`)
    - `DualSmale.dual_smale_degree_8_polynomial_strict` (strict `1/8 < ‖P(ζ)/ζ‖` or unique extremal)
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import DualSmale.PolynomialReduction
import DualSmale.DualSmaleEightComplete

open scoped BigOperators
open Polynomial Complex

namespace DualSmale

/-- In characteristic zero (`ℂ`), two polynomials with equal derivatives and equal values at `0`
    are identically equal. -/
theorem eq_of_derivative_eq_of_eval_zero (A B : ℂ[X])
    (hderiv : derivative A = derivative B)
    (heval0 : A.eval 0 = B.eval 0) : A = B := by
  ext k
  cases k with
  | zero =>
    simpa [Polynomial.coeff_zero_eq_eval_zero] using heval0
  | succ m =>
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff m) hderiv
    simp only [Polynomial.coeff_derivative] at hcoeff
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact mul_right_cancel₀ hm (by simpa [Nat.cast_add, Nat.cast_one] using hcoeff)

/-- For any `P : ℂ[X]` with `P.natDegree = n ≥ 1`, `(derivative P).natDegree = n - 1`. -/
theorem natDegree_derivative_eq_sub_one {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n) : (derivative P).natDegree = n - 1 := by
  have hle : (derivative P).natDegree ≤ n - 1 := by
    calc (derivative P).natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = n - 1 := by rw [hdeg]
  have hne : (derivative P).coeff (n - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hsub]
    have hlc : P.coeff n ≠ 0 := by
      rw [← hdeg]
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hn0 : ((n - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n - 1)
    exact mul_ne_zero hlc hn0
  have hge : n - 1 ≤ (derivative P).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  omega

/-- **General All-Degree (`n ≥ 2`) Fundamental Theorem of Algebra Bridge**:
    Every polynomial `P : ℂ[X]` of degree `n ≥ 2` normalized by `P(0) = 0` and `P'(0) = 1`
    admits an explicit `(n - 1)`-tuple of nonzero inverse critical points `w : Fin (n - 1) → ℂ`
    such that `P = polyFromInvCrits n w`. -/
theorem exists_invCrits_representation {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    ∃ w : Fin (n - 1) → ℂ, (∀ j, w j ≠ 0) ∧ P = polyFromInvCrits n w := by
  set Q : ℂ[X] := derivative P
  have hQdeg : Q.natDegree = n - 1 := natDegree_derivative_eq_sub_one (by omega) P hdeg
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP'0
    exact zero_ne_one hP'0
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = n - 1 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hQdeg]
  have hQ_fac : Q = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hQdeg])).symm
  -- Order the multiset of `n - 1` roots into a list / `Fin (n - 1)` tuple
  let L : List ℂ := Q.roots.toList
  have hL_len : L.length = n - 1 := by
    simp [L, hcard]
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  let ζ : Fin (n - 1) → ℂ := fun k => L.get (Fin.cast hL_len.symm k)
  have hζ_ne : ∀ k : Fin (n - 1), ζ k ≠ 0 := by
    intro k h0
    have hmemL : ζ k ∈ L := List.get_mem L (Fin.cast hL_len.symm k)
    have hmemR : ζ k ∈ Q.roots := by rw [← hL_coe]; exact Multiset.mem_coe.mpr hmemL
    have hroot : Q.eval (ζ k) = 0 := (Polynomial.mem_roots hQne).mp hmemR
    rw [h0] at hroot
    exact one_ne_zero (hP'0.symm.trans hroot)
  let w : Fin (n - 1) → ℂ := fun k => (ζ k)⁻¹
  have hw_ne : ∀ k : Fin (n - 1), w k ≠ 0 := fun k => inv_ne_zero (hζ_ne k)
  -- Express `Q.eval z` as `Q.leadingCoeff * ∏ k, (z - ζ k)`
  have hQ_eval_prod : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * ∏ k : Fin (n - 1), (z - ζ k) := by
    intro z
    conv_lhs => rw [hQ_fac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    rw [← hL_coe]
    have h1 : (Multiset.map (Polynomial.eval z ∘ fun a : ℂ => X - C a) (L : Multiset ℂ)).prod =
        (L.map (fun a : ℂ => z - a)).prod := by
      rw [Multiset.map_coe, Multiset.prod_coe]
      congr 1
      apply List.map_congr_left
      intro a _
      simp
    rw [h1, ← List.prod_ofFn]
    have hlist : L.map (fun a : ℂ => z - a) = List.ofFn (fun k : Fin (n - 1) => z - ζ k) := by
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2
        simp [ζ]
    rw [hlist]
  -- Evaluate at `z = 0` to eliminate `Q.leadingCoeff`
  have h0_prod : Q.leadingCoeff * ∏ k : Fin (n - 1), (-ζ k) = 1 := by
    have := hQ_eval_prod 0
    simpa [hP'0] using this.symm
  -- Hence `Q.eval z = ∏ k, (1 - w k * z)` for every `z : ℂ`
  have hQ_eval_w : ∀ z : ℂ, Q.eval z = ∏ k : Fin (n - 1), (1 - w k * z) := by
    intro z
    have hprod_ne : (∏ k : Fin (n - 1), (-ζ k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k _ => neg_ne_zero.mpr (hζ_ne k))
    have hlc : Q.leadingCoeff = (∏ k : Fin (n - 1), (-ζ k))⁻¹ :=
      eq_inv_of_mul_eq_one_left h0_prod
    rw [hQ_eval_prod z, hlc, inv_mul_eq_div, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have hk : ζ k ≠ 0 := hζ_ne k
    dsimp only [w]
    field_simp [hk]
    ring
  -- Show `derivative P = derivative (polyFromInvCrits n w)` via `Polynomial.funext`
  have hderiv_eq : derivative P = derivative (polyFromInvCrits n w) := by
    apply Polynomial.funext
    intro z
    change Q.eval z = (derivative (polyFromInvCrits n w)).eval z
    rw [hQ_eval_w z, prod_one_sub_eq_sum_elemSym, derivative_polyFromInvCrits]
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hnn]
    have heval_sum : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval z =
        ∑ m ∈ Finset.range n, (-1 : ℂ) ^ m * elemSym (n - 1) w m * z ^ m := by
      change (Polynomial.evalRingHom z) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp
    exact heval_sum.symm
  -- Deduce `P = polyFromInvCrits n w` by uniqueness of antiderivative
  refine ⟨w, hw_ne, eq_of_derivative_eq_of_eval_zero P (polyFromInvCrits n w) hderiv_eq ?_⟩
  rw [hP0, polyFromInvCrits_eval_zero]

/-- Explicit closed form of `polyFromInvCrits n (fun _ => c)` when all critical points coincide:
    `P_c(z) = (1 - (1 - c * z)^n) / (n * c)`. -/
theorem polyFromInvCrits_const_eval {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (polyFromInvCrits n (fun _ => c)).eval z = (1 - (1 - c * z) ^ n) / ((n : ℂ) * c) := by
  let R : ℂ[X] := C (((n : ℂ) * c)⁻¹) * (1 - (1 - C c * X) ^ n)
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hRderiv : derivative R = derivative (polyFromInvCrits n (fun _ => c)) := by
    apply Polynomial.funext
    intro t
    have h1 : (derivative R).eval t = (1 - c * t) ^ (n - 1) := by
      have hd : derivative R = C (((n : ℂ) * c)⁻¹) * (C (n : ℂ) * (1 - C c * X) ^ (n - 1) * C c) := by
        dsimp only [R]
        rw [derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_sub, derivative_one, zero_sub, derivative_pow]
        have hd2 : derivative (1 - C c * X) = -C c := by
          rw [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
              derivative_X, mul_one, zero_sub]
        rw [hd2]
        ring
      rw [hd]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
      field_simp [hn0, hc]
    have h2 : (derivative (polyFromInvCrits n (fun _ => c))).eval t = (1 - c * t) ^ (n - 1) := by
      rw [derivative_polyFromInvCrits]
      have hev : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m) * X ^ m).eval t =
          ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m * t ^ m := by
        have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        rw [hnn]
        change (Polynomial.evalRingHom t) _ = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _; simp
      rw [hev, ← prod_one_sub_eq_sum_elemSym]
      simp
    rw [h1, h2]
  have hPeq : polyFromInvCrits n (fun _ => c) = R :=
    eq_of_derivative_eq_of_eval_zero _ _ hRderiv.symm (by rw [polyFromInvCrits_eval_zero, hR0])
  rw [hPeq]
  simp only [R, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
  rw [div_eq_inv_mul]

/-- **END-TO-END STRICT POLYNOMIAL THEOREM — DUAL SMALE CONJECTURE FOR DEGREE `n = 8`**:
    For EVERY complex polynomial `P : ℂ[X]` of degree `8` with `P(0) = 0` and `P'(0) = 1`:
    either there exists a nonzero critical point `ζ` (`P'(ζ) = 0`) with strictly
    `1 / 8 < ‖P(ζ) / ζ‖`, or `P` is the unique extremal polynomial
    `P(z) = (1 - (1 - c * z)^8) / (8 * c)` (for some `c ≠ 0`), at whose unique critical
    point `ζ = c⁻¹` equality `‖P(ζ) / ζ‖ = 1 / 8` holds. -/
theorem dual_smale_degree_8_polynomial_strict (P : ℂ[X])
    (hdeg : P.natDegree = 8)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 8 < ‖P.eval ζ / ζ‖) ∨
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 8) / (8 * c)) := by
  rcases exists_invCrits_representation (n := 8) (by omega) P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  rcases dual_smale_degree_8_complete w hw with ⟨j, hj⟩ | hall
  · left
    refine ⟨(w j)⁻¹, inv_ne_zero (hw j), ?_, ?_⟩
    · rw [hP]; exact is_critical_point_inv (n := 8) (by omega) w j (hw j)
    · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]
      rw [norm_mul, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num] at hj
      linarith
  · right
    refine ⟨w 0, hw 0, ?_⟩
    intro z
    have hw_const : w = (fun _ : Fin 7 => w 0) := funext hall
    rw [hP, hw_const]
    simpa using polyFromInvCrits_const_eval (n := 8) (by omega) (w 0) (hw 0) z

/-- **END-TO-END POLYNOMIAL THEOREM — DUAL SMALE MEAN VALUE CONJECTURE FOR DEGREE `n = 8`**:
    For EVERY complex polynomial `P : ℂ[X]` of degree `8` satisfying `P(0) = 0` and `P'(0) = 1`,
    there exists a nonzero critical point `ζ : ℂ` (`P'(ζ) = 0`) such that
    `(1 : ℝ) / 8 ≤ ‖P.eval ζ / ζ‖`.
    100% pure Lean 4.36.0 kernel proof (zero external verifiers, zero `sorry`, zero `native_decide`,
    strictly `[propext, Classical.choice, Quot.sound]`). -/
theorem dual_smale_degree_8_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 8)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 8 ≤ ‖P.eval ζ / ζ‖ := by
  rcases dual_smale_degree_8_polynomial_strict P hdeg hP0 hP'0 with ⟨ζ, hζ, hcrit, hlt⟩ | ⟨c, hc, hP⟩
  · exact ⟨ζ, hζ, hcrit, le_of_lt hlt⟩
  · refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_⟩
    · have hPeq : P = polyFromInvCrits 8 (fun _ => c) := by
        apply Polynomial.funext
        intro z
        rw [hP z, polyFromInvCrits_const_eval (n := 8) (by omega) c hc z]
        norm_num
      rw [hPeq]
      exact is_critical_point_inv (n := 8) (by omega) (fun _ => c) 0 hc
    · rw [hP c⁻¹, mul_inv_cancel₀ hc, sub_self, zero_pow (by norm_num : 8 ≠ 0), sub_zero]
      have hdiv : (1 : ℂ) / (8 * c) / c⁻¹ = (1 : ℂ) / 8 := by field_simp [hc]
      rw [hdiv]
      norm_num

end DualSmale
