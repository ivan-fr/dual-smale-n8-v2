/-
  DualSmale/PolynomialReduction.lean

  Exact algebraic formulation of the Dual Smale Mean Value Conjecture and exact
  integer-coefficient identities for degree n = 8:
    105 * 8 * P(1)       = 420 - 140 e_1 + 70 e_2 - 42 e_3 + 28 e_4 - 20 e_5 + 15 e_6
    105 * 8 * G_8(w)     = 420 - 840 w + 1050 w^2 - 840 w^3 + 420 w^4 - 120 w^5 + 15 w^6
    105 * 8 * H_8(a, v)  = (420 - 700 v + 700 v^2 - 420 v^3 + 140 v^4 - 20 v^5)
                         + a * (-140 + 350 v - 420 v^2 + 280 v^3 - 100 v^4 + 15 v^5)
    105 * 8 * w_j^6 * P(zeta_j)/zeta_j = sum_{r=0}^5 e_r(w_{-j}) * A_r(w_j)
-/

import DualSmale.GraceWalshSzego

open scoped BigOperators
open Polynomial Complex

namespace DualSmale

private lemma eval_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  change (Polynomial.evalRingHom z) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom z) (f i)
  exact map_sum (Polynomial.evalRingHom z) f s

/-- Normalized critical-point divided difference `P(zeta_j) / zeta_j` expressed purely
    in terms of the inverse critical points `w : Fin (n - 1) → ℂ` (where `w_k = 1 / zeta_k`),
    so `P'(z) = ∏_{k} (1 - w_k z)` and `P(z)/z = ∑_{m=0}^{n-1} (-1)^m e_m(w) z^m / (m + 1)`.
    Evaluated at `zeta = 1 / w_j`, `P(zeta_j) / zeta_j = ∑_{m=0}^{n-1} (-1)^m e_m(w / w_j) / (m + 1)`. -/
noncomputable def dualSmaleQuotient (n : ℕ) (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  ∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) (fun k => w k / w j) m

/-- Polynomial `P_w(z) = ∑_{m=0}^{n-1} (-1)^m e_m(w) z^{m+1} / (m + 1)`. -/
noncomputable def polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) : ℂ[X] :=
  ∑ m ∈ Finset.range n, C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m) * X ^ (m + 1)

/-- At `z = 0`, `polyFromInvCrits` vanishes. -/
theorem polyFromInvCrits_eval_zero (n : ℕ) (w : Fin (n - 1) → ℂ) :
    (polyFromInvCrits n w).eval 0 = 0 := by
  unfold polyFromInvCrits
  rw [eval_finset_sum_c]
  apply Finset.sum_eq_zero
  intro m _
  simp

/-- Derivative of `polyFromInvCrits` equals `∑_{m=0}^{n-1} (-1)^m e_m(w) X^m`. -/
theorem derivative_polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) :
    derivative (polyFromInvCrits n w) =
      ∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m := by
  unfold polyFromInvCrits
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  congr 2
  field_simp [hm]

/-- At `z = 0`, `P'_w(0) = 1` for all `n ≥ 1`. -/
theorem derivative_polyFromInvCrits_eval_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ) :
    (derivative (polyFromInvCrits n w)).eval 0 = 1 := by
  rw [derivative_polyFromInvCrits, eval_finset_sum_c]
  cases n with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k,
        (C ((-1 : ℂ) ^ (x + 1) * elemSym (k + 1 - 1) w (x + 1)) * X ^ (x + 1)).eval 0 = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp
    rw [hrest, zero_add]
    have he0 : elemSym (k + 1 - 1) w 0 = 1 := by cases k <;> rfl
    simp [eval_C]
    exact he0

/-- Product expansion: `∏_{k : Fin m} (1 - w_k * z) = ∑_{d=0}^m (-1)^d e_d(w) z^d`. -/
theorem prod_one_sub_eq_sum_elemSym :
    ∀ (m : ℕ) (w : Fin m → ℂ) (z : ℂ),
      (∏ k : Fin m, (1 - w k * z)) = ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m w d * z ^ d := by
  intro m
  induction m with
  | zero =>
    intro w z
    simp [elemSym]
  | succ m ih =>
    intro w z
    rw [Fin.prod_univ_castSucc, ih (fun i => w i.castSucc) z]
    have hgt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
      intro n
      induction n with
      | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
      | succ n ihn =>
        intro v k hk
        cases k with
        | zero => omega
        | succ k =>
          simp only [elemSym]
          rw [ihn _ (k + 1) (by omega), ihn _ k (by omega), mul_zero, add_zero]
    have hlast : elemSym m (fun i => w i.castSucc) (m + 1) = 0 := hgt m _ (m + 1) (by omega)
    symm
    rw [Finset.sum_range_succ']
    have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
    rw [he0_succ]
    simp only [pow_zero, mul_one]
    have hsplit : ∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym (m + 1) w (d + 1) * z ^ (d + 1) =
        (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) -
        (w (Fin.last m) * z) * (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [elemSym]
      ring
    rw [hsplit]
    have h1 : (∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) + 1 =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d := by
      rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
      simp [he0]
    linear_combination h1

/-- Every `zeta_j = (w j)⁻¹` (when `w j ≠ 0`) is a critical point of `polyFromInvCrits n w`. -/
theorem is_critical_point_inv {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (derivative (polyFromInvCrits n w)).eval (w j)⁻¹ = 0 := by
  rw [derivative_polyFromInvCrits, eval_finset_sum_c]
  have h1 : ∑ m ∈ Finset.range n,
      (C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval (w j)⁻¹ =
      ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) w m * ((w j)⁻¹) ^ m := by
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hnn]
    apply Finset.sum_congr rfl
    intro m _; simp
  rw [h1, ← prod_one_sub_eq_sum_elemSym]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [mul_inv_cancel₀ hwj, sub_self]

/-- Evaluation formula: `(P_w (w_j⁻¹)) / (w_j⁻¹) = dualSmaleQuotient n w j`. -/
theorem eval_div_eq_dualSmaleQuotient {n : ℕ} (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (polyFromInvCrits n w).eval (w j)⁻¹ / (w j)⁻¹ = dualSmaleQuotient n w j := by
  have hscale : ∀ (m : ℕ) (v : Fin m → ℂ) (c : ℂ) (d : ℕ),
      elemSym m (fun i => v i * c) d = elemSym m v d * c ^ d := by
    intro m
    induction m with
    | zero => intro v c d; cases d <;> simp [elemSym]
    | succ m ih =>
      intro v c d
      cases d with
      | zero => simp [elemSym]
      | succ d =>
        simp only [elemSym, ih]
        ring
  unfold polyFromInvCrits dualSmaleQuotient
  rw [eval_finset_sum_c, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv]
  rw [hscale]
  field_simp [hwj]
  rw [pow_succ']
  have h1 : w j * (1 / w j) = 1 := mul_one_div_cancel hwj
  linear_combination (elemSym (n - 1) w m * (1 / w j) ^ m) * h1

/-- When `w_0 = 1`, `P_w(1) / 1 = ∑_{m=0}^{n-2} (-1)^m e_m(w_rest) / ((m + 1)(m + 2))`.
    This is the exact multiaffine symmetric form of degree `n - 2` in the remaining `n - 2`
    inverse critical points! -/
noncomputable def P1Form (n : ℕ) (w_rest : Fin (n - 2) → ℂ) : ℂ :=
  symMultiaffine (n - 2) (fun m => (-1 : ℂ) ^ m / (((m + 1) * (m + 2) : ℕ) : ℂ)) w_rest

/-- Diagonal polynomial `G_n(w) = ∑_{m=0}^{n-2} (-1)^m C(n-2, m) w^m / ((m+1)(m+2))`. -/
noncomputable def GnPoly (n : ℕ) (w : ℂ) : ℂ :=
  P1Form n (fun _ => w)

/-- Exact identity relating `dualSmaleQuotient` at the minimal-modulus critical point (`w_last = 1`)
    to the symmetric multiaffine form `P1Form n`! -/
theorem dualSmaleQuotient_at_one (n : ℕ) (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hlast : w ⟨n - 2, by omega⟩ = 1) :
    dualSmaleQuotient n w ⟨n - 2, by omega⟩ =
      P1Form n (fun i => w ⟨i.val, by omega⟩) := by
  -- Set m = n - 2 so n - 1 = m + 1 and n = m + 2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold dualSmaleQuotient P1Form symMultiaffine
  have hdiv : (fun k : Fin (m + 1) => w k / w (Fin.last m)) = w := by
    ext k
    have hl : w (Fin.last m) = 1 := hlast
    rw [hl, div_one]
  change (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
      elemSym (m + 1) (fun k => w k / w (Fin.last m)) k) =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℂ) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ)) *
        elemSym m (fun i => w i.castSucc) k
  rw [hdiv]
  have hvlast : w (Fin.last m) = 1 := hlast
  -- Rewrite elemSym (m + 1) w k using recurrence
  have hgt : ∀ (k : ℕ), m < k → elemSym m (fun i => w i.castSucc) k = 0 := by
    intro k hk
    have hgen : ∀ (r : ℕ) (u : Fin r → ℂ) (d : ℕ), r < d → elemSym r u d = 0 := by
      intro r
      induction r with
      | zero => intro u d hd; cases d with | zero => omega | succ d => simp [elemSym]
      | succ r ihr =>
        intro u d hd
        cases d with
        | zero => omega
        | succ d =>
          simp only [elemSym]
          rw [ihr _ (d + 1) (by omega), ihr _ d (by omega), mul_zero, add_zero]
    exact hgen m _ k hk
  -- Split the LHS sum (range (m+2)) into k = 0 and k = j + 1
  rw [Finset.sum_range_succ']
  have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
  rw [he0_succ]
  simp only [pow_zero, Nat.cast_one, div_one, mul_one, zero_add]
  -- Now split each term j+1 using elemSym (m+1) w (j+1) = e_{j+1} + 1 * e_j
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym (m + 1) w (j + 1) =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) +
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elemSym, hvlast, one_mul]
    ring
  rw [hsplit]
  have hshift : (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) + 1 =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j := by
    rw [Finset.sum_range_succ, hgt (m + 1) (by omega), mul_zero, add_zero]
    rw [Finset.sum_range_succ']
    have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
    simp only [he0, pow_zero, zero_add, Nat.cast_one, div_one, mul_one]
  have hsum : (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) +
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) + 1 =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) +
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) := by
    linear_combination hshift
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((j + 1) * (j + 2) : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) * ((j + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  have hcast2 : ((j + 2 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  field_simp [h1, h2]
  rw [hcast2]
  ring

/-- **Exact Integer-Coefficient Identity for `105 * 8 * P(1)` at degree `n = 8`**:
    `105 * 8 * P1Form 8 w = 420 - 140 e_1 + 70 e_2 - 42 e_3 + 28 e_4 - 20 e_5 + 15 e_6`. -/
theorem exact_p1_deg8_integer_identity (w : Fin 6 → ℂ) :
    (105 : ℂ) * 8 * P1Form 8 w =
      420 - 140 * elemSym 6 w 1 + 70 * elemSym 6 w 2 - 42 * elemSym 6 w 3 +
      28 * elemSym 6 w 4 - 20 * elemSym 6 w 5 + 15 * elemSym 6 w 6 := by
  unfold P1Form symMultiaffine
  simp only [show 8 - 2 = 6 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  have he0 : elemSym 6 w 0 = 1 := rfl
  rw [he0]
  norm_num
  ring

/-- **Exact Integer-Coefficient Identity for `105 * 8 * G_8(w)`**:
    `105 * 8 * GnPoly 8 w = 420 - 840 w + 1050 w^2 - 840 w^3 + 420 w^4 - 120 w^5 + 15 w^6`. -/
theorem exact_G8_integer_identity (w : ℂ) :
    (105 : ℂ) * 8 * GnPoly 8 w =
      420 - 840 * w + 1050 * w ^ 2 - 840 * w ^ 3 + 420 * w ^ 4 - 120 * w ^ 5 + 15 * w ^ 6 := by
  unfold GnPoly
  rw [exact_p1_deg8_integer_identity]
  simp only [elemSym_const]
  norm_num [Nat.choose]
  ring

/-- **Exact Integer-Coefficient Identity for `105 * 8 * H_8(a, v)`**:
    For `w = ![a, v, v, v, v, v]`,
    `105 * 8 * P1Form 8 w = (420 - 700 v + 700 v^2 - 420 v^3 + 140 v^4 - 20 v^5) + a * (-140 + 350 v - 420 v^2 + 280 v^3 - 100 v^4 + 15 v^5)`. -/
theorem exact_H8_integer_identity (a v : ℂ) :
    (105 : ℂ) * 8 * P1Form 8 (fun i : Fin 6 => if i = Fin.last 5 then a else v) =
      (420 - 700 * v + 700 * v ^ 2 - 420 * v ^ 3 + 140 * v ^ 4 - 20 * v ^ 5) +
      a * (-140 + 350 * v - 420 * v ^ 2 + 280 * v ^ 3 - 100 * v ^ 4 + 15 * v ^ 5) := by
  rw [exact_p1_deg8_integer_identity]
  -- Evaluate elemSym 6 on (v, v, v, v, v, a)
  have hcast : (fun i : Fin 5 => (fun j : Fin 6 => if j = Fin.last 5 then a else v) i.castSucc) = fun _ => v := by
    ext i
    dsimp only
    exact ite_eq_right_iff.mpr (fun h => (Fin.castSucc_ne_last i h).elim)
  have hlast : (fun j : Fin 6 => if j = Fin.last 5 then a else v) (Fin.last 5) = a := by simp
  have he : ∀ k, elemSym 6 (fun j : Fin 6 => if j = Fin.last 5 then a else v) (k + 1) =
      elemSym 5 (fun _ => v) (k + 1) + a * elemSym 5 (fun _ => v) k := by
    intro k
    change elemSym 5 (fun i => (fun j : Fin 6 => if j = Fin.last 5 then a else v) i.castSucc) (k + 1) +
        (fun j : Fin 6 => if j = Fin.last 5 then a else v) (Fin.last 5) *
        elemSym 5 (fun i => (fun j : Fin 6 => if j = Fin.last 5 then a else v) i.castSucc) k = _
    rw [hcast, hlast]
  rw [he 0, he 1, he 2, he 3, he 4, he 5]
  simp only [elemSym_const]
  norm_num [Nat.choose]
  ring

/-- **Exact Integer-Coefficient Identity for `105 * 8 * w_j^6 * Q_j(w)`** (the polynomial identity
    used in `eval_qj_rigorous` with zero quadrature floats!). -/
theorem exact_qj_deg8_integer_identity (wj : ℂ) (hwj : wj ≠ 0) (w_other : Fin 5 → ℂ) :
    (105 : ℂ) * 8 * wj ^ 6 *
      P1Form 8 (Fin.cons (1 / wj) (fun i => w_other i / wj)) =
      (420 * wj ^ 6 - 140 * wj ^ 5)
      + elemSym 5 w_other 1 * (-140 * wj ^ 5 + 70 * wj ^ 4)
      + elemSym 5 w_other 2 * (70 * wj ^ 4 - 42 * wj ^ 3)
      + elemSym 5 w_other 3 * (-42 * wj ^ 3 + 28 * wj ^ 2)
      + elemSym 5 w_other 4 * (28 * wj ^ 2 - 20 * wj)
      + elemSym 5 w_other 5 * (-20 * wj + 15) := by
  have hcons : ∀ (m : ℕ) (x : ℂ) (u : Fin m → ℂ) (k : ℕ),
      elemSym (m + 1) (Fin.cons x u) (k + 1) = elemSym m u (k + 1) + x * elemSym m u k := by
    intro m
    induction m with
    | zero =>
      intro x u k
      cases k with
      | zero => simp [elemSym]
      | succ k => simp [elemSym]
    | succ m ih =>
      intro x u k
      have hcast : (fun i : Fin (m + 1) => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) =
          (Fin.cons x (fun i : Fin m => u i.castSucc) : Fin (m + 1) → ℂ) := by
        ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rfl
        · rfl
      have hlast : (Fin.cons x u : Fin (m + 2) → ℂ) (Fin.last (m + 1)) = u (Fin.last m) := rfl
      change elemSym (m + 1) (fun i => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) (k + 1) +
          (Fin.cons x u : Fin (m + 2) → ℂ) (Fin.last (m + 1)) *
          elemSym (m + 1) (fun i => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) k = _
      rw [hcast, hlast]
      cases k with
      | zero =>
        rw [ih x (fun i => u i.castSucc) 0]
        have he0 : elemSym (m + 1) (Fin.cons x (fun i => u i.castSucc)) 0 = 1 := rfl
        have he0' : elemSym (m + 1) u 0 = 1 := rfl
        have he1 : elemSym (m + 1) u 1 = elemSym m (fun i => u i.castSucc) 1 + u (Fin.last m) * elemSym m (fun i => u i.castSucc) 0 := rfl
        have he0'' : elemSym m (fun i => u i.castSucc) 0 = 1 := by cases m <;> rfl
        rw [he0, he0', he1, he0'']
        ring
      | succ k =>
        rw [ih x (fun i => u i.castSucc) (k + 1), ih x (fun i => u i.castSucc) k]
        change _ = (elemSym m (fun i => u i.castSucc) (k + 2) + u (Fin.last m) * elemSym m (fun i => u i.castSucc) (k + 1)) +
            x * (elemSym m (fun i => u i.castSucc) (k + 1) + u (Fin.last m) * elemSym m (fun i => u i.castSucc) k)
        ring
  have hscale : ∀ (m : ℕ) (u : Fin m → ℂ) (c : ℂ) (d : ℕ),
      elemSym m (fun i => u i / c) d = elemSym m u d / c ^ d := by
    intro m
    induction m with
    | zero => intro u c d; cases d <;> simp [elemSym]
    | succ m ih =>
      intro u c d
      cases d with
      | zero => simp [elemSym]
      | succ d =>
        simp only [elemSym, ih]
        by_cases hc : c = 0
        · simp [hc, pow_succ]
        · field_simp [hc]
          ring
  have hgt6 : elemSym 5 w_other 6 = 0 := by
    have hgen : ∀ (r : ℕ) (u : Fin r → ℂ) (d : ℕ), r < d → elemSym r u d = 0 := by
      intro r
      induction r with
      | zero => intro u d hd; cases d with | zero => omega | succ d => simp [elemSym]
      | succ r ihr =>
        intro u d hd
        cases d with
        | zero => omega
        | succ d =>
          simp only [elemSym]
          rw [ihr _ (d + 1) (by omega), ihr _ d (by omega), mul_zero, add_zero]
    exact hgen 5 w_other 6 (by omega)
  have he0 : elemSym 5 w_other 0 = 1 := rfl
  have hmul : (105 : ℂ) * 8 * wj ^ 6 *
      P1Form 8 (Fin.cons (1 / wj) (fun i => w_other i / wj)) =
      wj ^ 6 * ((105 : ℂ) * 8 * P1Form 8 (Fin.cons (1 / wj) (fun i => w_other i / wj))) := by ring
  rw [hmul, exact_p1_deg8_integer_identity]
  rw [hcons 5 (1 / wj) _ 0, hcons 5 (1 / wj) _ 1, hcons 5 (1 / wj) _ 2,
      hcons 5 (1 / wj) _ 3, hcons 5 (1 / wj) _ 4, hcons 5 (1 / wj) _ 5]
  simp only [hscale, he0, hgt6]
  field_simp [hwj]
  ring

end DualSmale
