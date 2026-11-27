/-
  DualSmale/TwoVarGWS.lean

  The Three-Critical-Points / Two-Variable Grace-Walsh-Szego Collapse for degree n = 8:
    1. Exact scale, conjugation, and permutation symmetries of `dualSmaleQuotient`.
    2. Exact 4-variable symmetric multiaffine identities expressing
       `105 * 8 * dualSmaleQuotient 8 w j` (for `j = 0, 1, 2`) in terms of
       `w_1, w_2` and `(w_3, w_4, w_5, w_6)`.
    3. `two_var_gws_combo_collapse` & `two_var_gws_exceeds_one`:
       For any linear combination `α1 * Q1 + α2 * Q2 + α3 * Q3`, GWS on `D(0, R)`
       collapses `(w_3, w_4, w_5, w_6)` to a single variable `v` with `‖v‖ ≤ R`.
    4. `one_var_gws_combo_collapse` & `one_var_gws_exceeds_one`:
       5-variable GWS collapse for `H8(w_1, v) + λ * H8(w_1⁻¹, v / w_1)`.
    5. `inv_taylor_decomp` and `poly6_taylor_shift_bound`:
       Exact algebraic identity `w⁻¹ - c⁻¹ = -(w - c)/c^2 + (w - c)^2/(c^2 w)` and
       degree-6 Horner-Taylor shift bound keeping full cancellation at `(c2, c3, v)`.
-/

import DualSmale.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmale

/-- Scale invariance of `dualSmaleQuotient`: dividing all `w_k` by nonzero `c` leaves it unchanged. -/
theorem dualSmaleQuotient_scale {n : ℕ} (w : Fin (n - 1) → ℂ) {c : ℂ} (hc : c ≠ 0)
    (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => w k / c) j = dualSmaleQuotient n w j := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hfun : (fun k => (w k / c) / (w j / c)) = (fun k => w k / w j) := by
    ext k; exact div_div_div_cancel_right₀ hc (w k) (w j)
  rw [hfun]

/-- Conjugation symmetry of `elemSym`. -/
lemma elemSym_conj : ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ),
    elemSym m (fun i => starRingEnd ℂ (v i)) k = starRingEnd ℂ (elemSym m v k) := by
  intro m
  induction m with
  | zero =>
    intro v k; cases k <;> simp [elemSym]
  | succ m ih =>
    intro v k
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, map_add, map_mul]
      rw [ih (fun i => v i.castSucc) (k + 1), ih (fun i => v i.castSucc) k]

/-- Conjugation symmetry of `dualSmaleQuotient`: preserves norm! -/
theorem dualSmaleQuotient_conj {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) :
    dualSmaleQuotient n (fun k => starRingEnd ℂ (w k)) j =
      starRingEnd ℂ (dualSmaleQuotient n w j) := by
  unfold dualSmaleQuotient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hfun : (fun k => starRingEnd ℂ (w k) / starRingEnd ℂ (w j)) =
      (fun k => starRingEnd ℂ (w k / w j)) := by
    ext k; exact (map_div₀ (starRingEnd ℂ) (w k) (w j)).symm
  rw [hfun, elemSym_conj, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]

/-- Permutation invariance of `elemSym` (via `prod_one_sub_eq_sum_elemSym` / polynomial identity). -/
lemma elemSym_perm {m : ℕ} (v : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, elemSym m (v ∘ σ) k = elemSym m v k := by
  -- Use polynomial equality: ∏ (1 - v(σ i) X) = ∏ (1 - v i X)!
  have hpoly : ∀ z : ℂ,
      (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (v ∘ σ) d * z ^ d) =
      (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m v d * z ^ d) := by
    intro z
    rw [← prod_one_sub_eq_sum_elemSym, ← prod_one_sub_eq_sum_elemSym]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  -- Two complex polynomials that agree on all z : ℂ have equal coefficients!
  let P1 : Polynomial ℂ := ∑ d ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℂ) ^ d * elemSym m (v ∘ σ) d) * Polynomial.X ^ d
  let P2 : Polynomial ℂ := ∑ d ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℂ) ^ d * elemSym m v d) * Polynomial.X ^ d
  have hPeq : P1 = P2 := by
    apply Polynomial.funext
    intro z
    have hev : ∀ (f : ℕ → ℂ),
        (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d).eval z =
        ∑ d ∈ Finset.range (m + 1), f d * z ^ d := by
      intro f
      change (Polynomial.evalRingHom z) (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d) = _
      rw [map_sum]
      apply Finset.sum_congr rfl; intro d _; simp
    dsimp [P1, P2]; rw [hev, hev]; exact hpoly z
  intro k
  by_cases hk : k < m + 1
  · have hcoeff : P1.coeff k = P2.coeff k := by rw [hPeq]
    have hc : ∀ (f : ℕ → ℂ),
        (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d).coeff k = f k := by
      intro f
      change (Polynomial.lcoeff ℂ k) (∑ d ∈ Finset.range (m + 1), Polynomial.C (f d) * Polynomial.X ^ d) = f k
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.mem_range.mpr hk]
    dsimp [P1, P2] at hcoeff
    rw [hc, hc] at hcoeff
    have hne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact mul_left_cancel₀ hne hcoeff
  · -- For k > m, both elemSym vanish!
    have hzero : ∀ (n : ℕ) (u : Fin n → ℂ) (d : ℕ), n < d → elemSym n u d = 0 := by
      intro n
      induction n with
      | zero => intro u d hd; cases d with | zero => omega | succ d => simp [elemSym]
      | succ n ih =>
        intro u d hd
        cases d with
        | zero => omega
        | succ d => simp only [elemSym]; rw [ih _ (d + 1) (by omega), ih _ d (by omega)]; ring
    rw [hzero m (v ∘ σ) k (by omega), hzero m v k (by omega)]

/-- Permutation invariance of `dualSmaleQuotient`. -/
theorem dualSmaleQuotient_perm {n : ℕ} (w : Fin (n - 1) → ℂ) (σ : Equiv.Perm (Fin (n - 1)))
    (j : Fin (n - 1)) :
    dualSmaleQuotient n (w ∘ σ) j = dualSmaleQuotient n w (σ j) := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  exact elemSym_perm (fun k => w k / w (σ j)) σ m

/-- Exact degree-4 building blocks `J0, J1, J2` (scaled by `105 * 8 = 840`). -/
def J0 (v : ℂ) : ℂ := 420 - 560 * v + 420 * v ^ 2 - 168 * v ^ 3 + 28 * v ^ 4
def J1 (v : ℂ) : ℂ := 140 - 280 * v + 252 * v ^ 2 - 112 * v ^ 3 + 20 * v ^ 4
def J2 (v : ℂ) : ℂ := 70 - 168 * v + 168 * v ^ 2 - 80 * v ^ 3 + 15 * v ^ 4

/-- Exact 2-variable collapsed polynomials `Q1, Q2, Q3` (scaled by `105 * 8 = 840`). -/
def Q1 (w2 w3 v : ℂ) : ℂ := J0 v - (w2 + w3) * J1 v + w2 * w3 * J2 v
noncomputable def Q2 (w2 w3 v : ℂ) : ℂ := Q1 w2⁻¹ (w3 / w2) (v / w2)
noncomputable def Q3 (w2 w3 v : ℂ) : ℂ := Q2 w3 w2 v

/-- Exact `H_8` polynomial scaled by `105 * 8 = 840`: `H8Poly a v = 105 * 8 * H_8(a, v)`. -/
def H8Poly (a v : ℂ) : ℂ :=
  (420 - 700 * v + 700 * v ^ 2 - 420 * v ^ 3 + 140 * v ^ 4 - 20 * v ^ 5) +
  a * (-140 + 350 * v - 420 * v ^ 2 + 280 * v ^ 3 - 100 * v ^ 4 + 15 * v ^ 5)

/-- Coefficients of `Q1` as a 4-variable symmetric multiaffine form in `(w_3, w_4, w_5, w_6)`. -/
def q1Coeffs (w2 w3 : ℂ) : ℕ → ℂ
  | 0 => 420 - 140 * (w2 + w3) + 70 * (w2 * w3)
  | 1 => -140 + 70 * (w2 + w3) - 42 * (w2 * w3)
  | 2 => 70 - 42 * (w2 + w3) + 28 * (w2 * w3)
  | 3 => -42 + 28 * (w2 + w3) - 20 * (w2 * w3)
  | 4 => 28 - 20 * (w2 + w3) + 15 * (w2 * w3)
  | _ => 0

/-- Exact identity: `symMultiaffine 4 (q1Coeffs w2 w3) (fun _ => v) = Q1 w2 w3 v`. -/
lemma symMultiaffine_q1Coeffs_diag (w2 w3 v : ℂ) :
    symMultiaffine 4 (q1Coeffs w2 w3) (fun _ => v) = Q1 w2 w3 v := by
  have he : ∀ k : ℕ, elemSym 4 (fun _ : Fin 4 => v) k = (Nat.choose 4 k : ℂ) * v ^ k :=
    fun k => elemSym_const 4 v k
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, q1Coeffs]
  norm_num [Nat.choose]
  unfold Q1 J0 J1 J2
  ring

/-- Helper: splitting `elemSym 6 ![a, b, z0, z1, z2, z3] k` in terms of `elemSym 4 ![z0, z1, z2, z3]`. -/
lemma elemSym6_split (a b : ℂ) (z : Fin 4 → ℂ) :
    let u : Fin 6 → ℂ := ![z 0, z 1, z 2, z 3, a, b]
    elemSym 6 u 1 = elemSym 4 z 1 + (a + b) ∧
    elemSym 6 u 2 = elemSym 4 z 2 + (a + b) * elemSym 4 z 1 + a * b ∧
    elemSym 6 u 3 = elemSym 4 z 3 + (a + b) * elemSym 4 z 2 + a * b * elemSym 4 z 1 ∧
    elemSym 6 u 4 = elemSym 4 z 4 + (a + b) * elemSym 4 z 3 + a * b * elemSym 4 z 2 ∧
    elemSym 6 u 5 = (a + b) * elemSym 4 z 4 + a * b * elemSym 4 z 3 ∧
    elemSym 6 u 6 = a * b * elemSym 4 z 4 := by
  intro u
  have hu0 : ∀ i : Fin 4, u i.castSucc.castSucc = z i := by
    intro i; fin_cases i <;> rfl
  have h45 : elemSym 4 z 5 = 0 := by
    have hgt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
      intro n; induction n with
      | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
      | succ n ih => intro v k hk; cases k with | zero => omega | succ k =>
          simp only [elemSym]; rw [ih _ (k+1) (by omega), ih _ k (by omega)]; ring
    exact hgt 4 z 5 (by omega)
  have h46 : elemSym 4 z 6 = 0 := by
    have hgt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
      intro n; induction n with
      | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
      | succ n ih => intro v k hk; cases k with | zero => omega | succ k =>
          simp only [elemSym]; rw [ih _ (k+1) (by omega), ih _ k (by omega)]; ring
    exact hgt 4 z 6 (by omega)
  have h5_eq : ∀ k : ℕ, elemSym 5 (fun i : Fin 5 => u i.castSucc) k =
      if k = 0 then 1 else elemSym 4 z k + a * elemSym 4 z (k - 1) := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcast : (fun i : Fin 4 => u i.castSucc.castSucc) = z := funext hu0
      have hlast : u (Fin.last 4).castSucc = a := rfl
      change elemSym 4 (fun i : Fin 4 => u i.castSucc.castSucc) (k + 1) +
        u (Fin.last 4).castSucc * elemSym 4 (fun i : Fin 4 => u i.castSucc.castSucc) k = _
      rw [hcast, hlast]
  have h6_step : ∀ k : ℕ, elemSym 6 u (k + 1) =
      elemSym 5 (fun i : Fin 5 => u i.castSucc) (k + 1) +
      b * elemSym 5 (fun i : Fin 5 => u i.castSucc) k := by
    intro k; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6_step 0, h5_eq 1, h5_eq 0]; simp [elemSym]; ring
  · rw [h6_step 1, h5_eq 2, h5_eq 1]; simp [elemSym]; ring
  · rw [h6_step 2, h5_eq 3, h5_eq 2]; simp [elemSym]; ring
  · rw [h6_step 3, h5_eq 4, h5_eq 3]; simp [elemSym]; ring
  · rw [h6_step 4, h5_eq 5, h5_eq 4]; simp [h45]; ring
  · rw [h6_step 5, h5_eq 6, h5_eq 5]; simp [h45, h46]; ring

/-- Exact identity: `105 * 8 * dualSmaleQuotient 8 ![1, w2, w3, z0, z1, z2, z3] 0`
    equals `symMultiaffine 4 (q1Coeffs w2 w3) z`! -/
lemma quotient0_eq_symMultiaffine (w2 w3 : ℂ) (z : Fin 4 → ℂ) :
    let w : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    (105 : ℂ) * 8 * dualSmaleQuotient 8 w 0 = symMultiaffine 4 (q1Coeffs w2 w3) z := by
  intro w
  let u : Fin 6 → ℂ := ![z 0, z 1, z 2, z 3, w2, w3]
  -- Relate dualSmaleQuotient 8 w 0 to P1Form 8 u using permutation of Fin 7!
  have hq : dualSmaleQuotient 8 w 0 = P1Form 8 u := by
    let w' : Fin 7 → ℂ := fun i => if h : (i : ℕ) < 6 then u ⟨i, h⟩ else 1
    have hP1 := dualSmaleQuotient_at_one 8 (by omega) w' rfl
    have hperm_eq : dualSmaleQuotient 8 w 0 = dualSmaleQuotient 8 w' (Fin.last 6) := by
      let f : Fin 7 → Fin 7 := ![3, 4, 5, 6, 1, 2, 0]
      let g : Fin 7 → Fin 7 := ![6, 4, 5, 0, 1, 2, 3]
      let σ : Equiv.Perm (Fin 7) :=
        { toFun := f, invFun := g,
          left_inv := by intro i; fin_cases i <;> rfl,
          right_inv := by intro i; fin_cases i <;> rfl }
      have hcomp : w ∘ σ = w' := by
        ext i; fin_cases i <;> rfl
      have h0 : σ (Fin.last 6) = 0 := rfl
      rw [← h0, ← dualSmaleQuotient_perm (n := 8) w σ (Fin.last 6), hcomp]
    rw [hperm_eq]
    have hu_eq : (fun i : Fin (8 - 2) => w' ⟨i.1, by omega⟩) = u := by
      ext i; simp [w']
    simpa [hu_eq] using hP1
  rw [hq, exact_p1_deg8_integer_identity u]
  rcases elemSym6_split w2 w3 z with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [h1, h2, h3, h4, h5, h6]
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, q1Coeffs]
  have he0 : elemSym 4 z 0 = 1 := rfl
  rw [he0]
  ring

/-- Exact identity for `j = 1`: `105 * 8 * dualSmaleQuotient 8 w 1 = symMultiaffine 4 (q2Coeffs w2 w3) z`! -/
noncomputable def q2Coeffs (w2 w3 : ℂ) (k : ℕ) : ℂ :=
  q1Coeffs w2⁻¹ (w3 / w2) k * (w2⁻¹) ^ k

lemma symMultiaffine_q2Coeffs_diag (w2 w3 v : ℂ) :
    symMultiaffine 4 (q2Coeffs w2 w3) (fun _ => v) = Q2 w2 w3 v := by
  unfold Q2
  rw [← symMultiaffine_q1Coeffs_diag]
  unfold symMultiaffine q2Coeffs
  apply Finset.sum_congr rfl
  intro k _
  have hsc : elemSym 4 (fun _ : Fin 4 => v / w2) k = (w2⁻¹) ^ k * elemSym 4 (fun _ : Fin 4 => v) k := by
    rw [elemSym_const, elemSym_const, div_eq_mul_inv, mul_pow]; ring
  rw [hsc]; ring

lemma elemSym_scale_c : ∀ (n : ℕ) (v : Fin n → ℂ) (s : ℂ) (k : ℕ),
    elemSym n (fun i => s * v i) k = s ^ k * elemSym n v k := by
  intro n
  induction n with
  | zero => intro v s k; cases k <;> simp [elemSym]
  | succ n ih =>
    intro v s k
    cases k with
    | zero => simp [elemSym]
    | succ k => simp only [elemSym, ih]; ring

lemma quotient1_eq_symMultiaffine {w2 : ℂ} (hw2 : w2 ≠ 0) (w3 : ℂ) (z : Fin 4 → ℂ) :
    let w : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    (105 : ℂ) * 8 * dualSmaleQuotient 8 w 1 = symMultiaffine 4 (q2Coeffs w2 w3) z := by
  intro w
  -- Divide w by w2 and swap indices 0 and 1!
  let w_div : Fin 7 → ℂ := ![1, w2⁻¹, w3 / w2, z 0 / w2, z 1 / w2, z 2 / w2, z 3 / w2]
  have hq : dualSmaleQuotient 8 w 1 = dualSmaleQuotient 8 w_div 0 := by
    rw [← dualSmaleQuotient_scale (n := 8) w hw2 1]
    let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 1
    have hcomp : (fun k => w k / w2) ∘ σ = w_div := by
      ext i
      fin_cases i <;>
        (dsimp only [Function.comp_apply, σ];
         try rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
         simp [w, w_div, div_self hw2, one_div])
    have h0 : σ 0 = 1 := by decide
    rw [← h0, ← dualSmaleQuotient_perm (n := 8) (fun k => w k / w2) σ 0, hcomp]
  rw [hq]
  have h0 := quotient0_eq_symMultiaffine w2⁻¹ (w3 / w2) (fun i => z i / w2)
  change (105 : ℂ) * 8 * dualSmaleQuotient 8 w_div 0 = _ at h0
  rw [h0]
  unfold symMultiaffine q2Coeffs
  apply Finset.sum_congr rfl
  intro k _
  have hfun : (fun i : Fin 4 => z i / w2) = (fun i => w2⁻¹ * z i) := by
    ext i; rw [div_eq_mul_inv, mul_comm]
  rw [hfun, elemSym_scale_c]
  ring

lemma quotient2_eq_symMultiaffine (w2 : ℂ) {w3 : ℂ} (hw3 : w3 ≠ 0) (z : Fin 4 → ℂ) :
    let w : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    (105 : ℂ) * 8 * dualSmaleQuotient 8 w 2 = symMultiaffine 4 (q2Coeffs w3 w2) z := by
  intro w
  let w_sw : Fin 7 → ℂ := ![1, w3, w2, z 0, z 1, z 2, z 3]
  have hq : dualSmaleQuotient 8 w 2 = dualSmaleQuotient 8 w_sw 1 := by
    let σ : Equiv.Perm (Fin 7) := Equiv.swap 1 2
    have hcomp : w ∘ σ = w_sw := by
      ext i; fin_cases i <;> rfl
    have h1 : σ 1 = 2 := by decide
    rw [← h1, ← dualSmaleQuotient_perm (n := 8) w σ 1, hcomp]
  rw [hq]
  exact quotient1_eq_symMultiaffine hw3 w2 z

/-- **MAIN TWO-VARIABLE GWS COLLAPSE THEOREM (Degree `n = 8`)**:
    For ANY `w = ![1, w2, w3, z0, z1, z2, z3]` with `w2 ≠ 0`, `w3 ≠ 0`, `‖z_i‖ ≤ R` (`R > 0`),
    and ANY complex linear combination weights `α1, α2, α3 : ℂ`, there exists a SINGLE
    complex number `v` with `‖v‖ ≤ R` such that:
      `α1*(105*8*q0) + α2*(105*8*q1) + α3*(105*8*q2) = α1*Q1(w2,w3,v) + α2*Q2(w2,w3,v) + α3*Q3(w2,w3,v)`. -/
theorem two_var_gws_combo_collapse {w2 w3 : ℂ} (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (z : Fin 4 → ℂ) {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) (α1 α2 α3 : ℂ) :
    let w : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    ∃ v : ℂ, ‖v‖ ≤ R ∧
      α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0) +
      α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1) +
      α3 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 2) =
      α1 * Q1 w2 w3 v + α2 * Q2 w2 w3 v + α3 * Q3 w2 w3 v := by
  intro w
  rw [quotient0_eq_symMultiaffine w2 w3 z,
      quotient1_eq_symMultiaffine hw2 w3 z,
      quotient2_eq_symMultiaffine w2 hw3 z]
  let c : ℕ → ℂ := fun k => α1 * q1Coeffs w2 w3 k + α2 * q2Coeffs w2 w3 k + α3 * q2Coeffs w3 w2 k
  have hlin : ∀ u : Fin 4 → ℂ,
      α1 * symMultiaffine 4 (q1Coeffs w2 w3) u +
      α2 * symMultiaffine 4 (q2Coeffs w2 w3) u +
      α3 * symMultiaffine 4 (q2Coeffs w3 w2) u = symMultiaffine 4 c u := by
    intro u
    unfold symMultiaffine
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; dsimp only [c]; ring
  rw [hlin z]
  rcases grace_walsh_szego_disk (m := 4) (by omega) hR c z hz with ⟨v, hvR, heq⟩
  refine ⟨v, hvR, ?_⟩
  rw [heq, ← hlin (fun _ => v), symMultiaffine_q1Coeffs_diag,
      symMultiaffine_q2Coeffs_diag, symMultiaffine_q2Coeffs_diag]
  rfl

/-- **Two-Variable GWS Exceeds-One Criterion**:
    If `‖α1 * Q1(w2, w3, v) + α2 * Q2(w2, w3, v) + α3 * Q3(w2, w3, v)‖ > 105 * (‖α1‖ + ‖α2‖ + ‖α3‖)`
    for all `‖v‖ ≤ R`, then at least one of the three critical points `j ∈ {0, 1, 2}` has
    `1 < ‖8 * dualSmaleQuotient 8 w j‖`! -/
theorem two_var_gws_exceeds_one {w2 w3 : ℂ} (hw2 : w2 ≠ 0) (hw3 : w3 ≠ 0)
    (z : Fin 4 → ℂ) {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) (α1 α2 α3 : ℂ)
    (hbound : ∀ v : ℂ, ‖v‖ ≤ R →
      105 * (‖α1‖ + ‖α2‖ + ‖α3‖) < ‖α1 * Q1 w2 w3 v + α2 * Q2 w2 w3 v + α3 * Q3 w2 w3 v‖) :
    let w : Fin 7 → ℂ := ![1, w2, w3, z 0, z 1, z 2, z 3]
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ := by
  intro w
  rcases two_var_gws_combo_collapse hw2 hw3 z hR hz α1 α2 α3 with ⟨v, hvR, heq⟩
  have hgt := hbound v hvR
  rw [← heq] at hgt
  by_contra hle
  push Not at hle
  have h0 : ‖(8 : ℂ) * dualSmaleQuotient 8 w 0‖ ≤ 1 := hle 0
  have h1 : ‖(8 : ℂ) * dualSmaleQuotient 8 w 1‖ ≤ 1 := hle 1
  have h2 : ‖(8 : ℂ) * dualSmaleQuotient 8 w 2‖ ≤ 1 := hle 2
  have htri :
      ‖α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0) +
       α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1) +
       α3 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 2)‖ ≤
      105 * (‖α1‖ + ‖α2‖ + ‖α3‖) := by
    have ht1 := norm_add_le
      (α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0) + α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1))
      (α3 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 2))
    have ht2 := norm_add_le
      (α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0))
      (α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1))
    have hn0 : ‖α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0)‖ ≤ 105 * ‖α1‖ := by
      rw [show α1 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0) =
          (105 : ℂ) * α1 * ((8 : ℂ) * dualSmaleQuotient 8 w 0) by ring,
          norm_mul, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]
      nlinarith [norm_nonneg α1]
    have hn1 : ‖α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1)‖ ≤ 105 * ‖α2‖ := by
      rw [show α2 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1) =
          (105 : ℂ) * α2 * ((8 : ℂ) * dualSmaleQuotient 8 w 1) by ring,
          norm_mul, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]
      nlinarith [norm_nonneg α2]
    have hn2 : ‖α3 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 2)‖ ≤ 105 * ‖α3‖ := by
      rw [show α3 * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 2) =
          (105 : ℂ) * α3 * ((8 : ℂ) * dualSmaleQuotient 8 w 2) by ring,
          norm_mul, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]
      nlinarith [norm_nonneg α3]
    linarith
  linarith

/-- **One-Variable `H_8` GWS Collapse on `D(0, R)` (for Stage 1c & Phase 1 `psi1pt`)**:
    Given `w = ![1, w2, z0, z1, z2, z3, z4]` with `w2 ≠ 0` and `‖z_i‖ ≤ R` (`R > 0`),
    for any `λ : ℂ`, there exists `v` with `‖v‖ ≤ R` such that
      `105 * 8 * (q0 + λ * q1) = H8Poly w2 v + λ * H8Poly w2⁻¹ (v / w2)`. -/
def h8Coeffs (a : ℂ) : ℕ → ℂ
  | 0 => 420 - 140 * a
  | 1 => -140 + 70 * a
  | 2 => 70 - 42 * a
  | 3 => -42 + 28 * a
  | 4 => 28 - 20 * a
  | 5 => -20 + 15 * a
  | _ => 0

lemma symMultiaffine_h8Coeffs_diag (a v : ℂ) :
    symMultiaffine 5 (h8Coeffs a) (fun _ => v) = H8Poly a v := by
  have he : ∀ k : ℕ, elemSym 5 (fun _ : Fin 5 => v) k = (Nat.choose 5 k : ℂ) * v ^ k :=
    fun k => elemSym_const 5 v k
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, he, h8Coeffs]
  norm_num [Nat.choose]
  unfold H8Poly; ring

lemma elemSym6_split1 (a : ℂ) (z : Fin 5 → ℂ) :
    let u : Fin 6 → ℂ := ![z 0, z 1, z 2, z 3, z 4, a]
    elemSym 6 u 1 = elemSym 5 z 1 + a ∧
    elemSym 6 u 2 = elemSym 5 z 2 + a * elemSym 5 z 1 ∧
    elemSym 6 u 3 = elemSym 5 z 3 + a * elemSym 5 z 2 ∧
    elemSym 6 u 4 = elemSym 5 z 4 + a * elemSym 5 z 3 ∧
    elemSym 6 u 5 = elemSym 5 z 5 + a * elemSym 5 z 4 ∧
    elemSym 6 u 6 = a * elemSym 5 z 5 := by
  intro u
  have hu : (fun i : Fin 5 => u i.castSucc) = z := by ext i; fin_cases i <;> rfl
  have h56 : elemSym 5 z 6 = 0 := by
    have hgt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
      intro n; induction n with
      | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
      | succ n ih => intro v k hk; cases k with | zero => omega | succ k =>
          simp only [elemSym]; rw [ih _ (k+1) (by omega), ih _ k (by omega)]; ring
    exact hgt 5 z 6 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 1 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 0 = _
    rw [hu]; simp [elemSym]
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 2 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 1 = _
    rw [hu]
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 3 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 2 = _
    rw [hu]
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 4 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 3 = _
    rw [hu]
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 5 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 4 = _
    rw [hu]
  · change elemSym 5 (fun i : Fin 5 => u i.castSucc) 6 + a * elemSym 5 (fun i : Fin 5 => u i.castSucc) 5 = _
    rw [hu, h56, zero_add]

lemma quotient0_eq_h8_symMultiaffine (w2 : ℂ) (z : Fin 5 → ℂ) :
    let w : Fin 7 → ℂ := ![1, w2, z 0, z 1, z 2, z 3, z 4]
    (105 : ℂ) * 8 * dualSmaleQuotient 8 w 0 = symMultiaffine 5 (h8Coeffs w2) z := by
  intro w
  let u : Fin 6 → ℂ := ![z 0, z 1, z 2, z 3, z 4, w2]
  have hq : dualSmaleQuotient 8 w 0 = P1Form 8 u := by
    let w' : Fin 7 → ℂ := fun i => if h : (i : ℕ) < 6 then u ⟨i, h⟩ else 1
    have hP1 := dualSmaleQuotient_at_one 8 (by omega) w' rfl
    have hperm_eq : dualSmaleQuotient 8 w 0 = dualSmaleQuotient 8 w' (Fin.last 6) := by
      let f : Fin 7 → Fin 7 := ![2, 3, 4, 5, 6, 1, 0]
      let g : Fin 7 → Fin 7 := ![6, 5, 0, 1, 2, 3, 4]
      let σ : Equiv.Perm (Fin 7) :=
        { toFun := f, invFun := g,
          left_inv := by intro i; fin_cases i <;> rfl,
          right_inv := by intro i; fin_cases i <;> rfl }
      have hcomp : w ∘ σ = w' := by ext i; fin_cases i <;> rfl
      have h0 : σ (Fin.last 6) = 0 := rfl
      rw [← h0, ← dualSmaleQuotient_perm (n := 8) w σ (Fin.last 6), hcomp]
    rw [hperm_eq]
    have hu_eq : (fun i : Fin (8 - 2) => w' ⟨i.1, by omega⟩) = u := by
      ext i; simp [w']
    simpa [hu_eq] using hP1
  rw [hq, exact_p1_deg8_integer_identity u]
  rcases elemSym6_split1 w2 z with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [h1, h2, h3, h4, h5, h6]
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h8Coeffs]
  have he0 : elemSym 5 z 0 = 1 := rfl
  rw [he0]; ring

theorem one_var_gws_combo_exceeds_one {w2 : ℂ} (hw2 : w2 ≠ 0) (z : Fin 5 → ℂ)
    {R : ℝ} (hR : 0 < R) (hz : ∀ i, ‖z i‖ ≤ R) (lam : ℂ)
    (hbound : ∀ v : ℂ, ‖v‖ ≤ R →
      105 * (1 + ‖lam‖) < ‖H8Poly w2 v + lam * H8Poly w2⁻¹ (v / w2)‖) :
    let w : Fin 7 → ℂ := ![1, w2, z 0, z 1, z 2, z 3, z 4]
    ∃ j : Fin 7, 1 < ‖(8 : ℂ) * dualSmaleQuotient 8 w j‖ := by
  intro w
  let c1 : ℕ → ℂ := fun k => h8Coeffs w2⁻¹ k * (w2⁻¹) ^ k
  have hq1 : (105 : ℂ) * 8 * dualSmaleQuotient 8 w 1 = symMultiaffine 5 c1 z := by
    let w_div : Fin 7 → ℂ := ![1, w2⁻¹, z 0 / w2, z 1 / w2, z 2 / w2, z 3 / w2, z 4 / w2]
    have hq : dualSmaleQuotient 8 w 1 = dualSmaleQuotient 8 w_div 0 := by
      rw [← dualSmaleQuotient_scale (n := 8) w hw2 1]
      let σ : Equiv.Perm (Fin 7) := Equiv.swap 0 1
      have hcomp : (fun k => w k / w2) ∘ σ = w_div := by
        ext i
        fin_cases i <;>
          (dsimp only [Function.comp_apply, σ];
           try rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
           simp [w, w_div, div_self hw2, one_div])
      have h0 : σ 0 = 1 := by decide
      rw [← h0, ← dualSmaleQuotient_perm (n := 8) (fun k => w k / w2) σ 0, hcomp]
    rw [hq]
    have h0 := quotient0_eq_h8_symMultiaffine w2⁻¹ (fun i => z i / w2)
    change (105 : ℂ) * 8 * dualSmaleQuotient 8 w_div 0 = _ at h0
    rw [h0]
    unfold symMultiaffine c1
    apply Finset.sum_congr rfl; intro k _
    have hfun : (fun i : Fin 5 => z i / w2) = (fun i => w2⁻¹ * z i) := by
      ext i; rw [div_eq_mul_inv, mul_comm]
    rw [hfun, elemSym_scale_c]; ring
  let c : ℕ → ℂ := fun k => h8Coeffs w2 k + lam * c1 k
  have hlin : ∀ u : Fin 5 → ℂ,
      symMultiaffine 5 (h8Coeffs w2) u + lam * symMultiaffine 5 c1 u = symMultiaffine 5 c u := by
    intro u; unfold symMultiaffine
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; dsimp only [c]; ring
  rcases grace_walsh_szego_disk (m := 5) (by omega) hR c z hz with ⟨v, hvR, heq⟩
  have hc1_diag : symMultiaffine 5 c1 (fun _ => v) = H8Poly w2⁻¹ (v / w2) := by
    rw [← symMultiaffine_h8Coeffs_diag]
    unfold symMultiaffine c1
    apply Finset.sum_congr rfl; intro k _
    have hsc : elemSym 5 (fun _ : Fin 5 => v / w2) k = (w2⁻¹) ^ k * elemSym 5 (fun _ : Fin 5 => v) k := by
      rw [elemSym_const, elemSym_const, div_eq_mul_inv, mul_pow]; ring
    rw [hsc]; ring
  have hcomb : (105 : ℂ) * 8 * dualSmaleQuotient 8 w 0 + lam * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1) =
      H8Poly w2 v + lam * H8Poly w2⁻¹ (v / w2) := by
    rw [quotient0_eq_h8_symMultiaffine w2 z, hq1, hlin z, heq, ← hlin (fun _ => v),
        symMultiaffine_h8Coeffs_diag, hc1_diag]
  have hgt := hbound v hvR
  rw [← hcomb] at hgt
  by_contra hle; push Not at hle
  have h0 : ‖(8 : ℂ) * dualSmaleQuotient 8 w 0‖ ≤ 1 := hle 0
  have h1 : ‖(8 : ℂ) * dualSmaleQuotient 8 w 1‖ ≤ 1 := hle 1
  have ht := norm_add_le ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 0)
    (lam * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1))
  have hn0 : ‖(105 : ℂ) * 8 * dualSmaleQuotient 8 w 0‖ ≤ 105 := by
    rw [show (105 : ℂ) * 8 * dualSmaleQuotient 8 w 0 = (105 : ℂ) * ((8 : ℂ) * dualSmaleQuotient 8 w 0) by ring,
        norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]; linarith
  have hn1 : ‖lam * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1)‖ ≤ 105 * ‖lam‖ := by
    rw [show lam * ((105 : ℂ) * 8 * dualSmaleQuotient 8 w 1) =
        (105 : ℂ) * lam * ((8 : ℂ) * dualSmaleQuotient 8 w 1) by ring,
        norm_mul, norm_mul, show ‖(105 : ℂ)‖ = 105 by norm_num]; nlinarith [norm_nonneg lam]
  linarith

/-- **Exact `1/w` Taylor Decomposition**:
    `w⁻¹ - c⁻¹ = -(w - c) * (c⁻¹)^2 + (w - c)^2 * (c⁻¹)^2 * w⁻¹` for `w ≠ 0, c ≠ 0`. -/
theorem inv_taylor_decomp {w c : ℂ} (hw : w ≠ 0) (hc : c ≠ 0) :
    w⁻¹ - c⁻¹ = -(w - c) * c⁻¹ ^ 2 + (w - c) ^ 2 * (c⁻¹ ^ 2 * w⁻¹) := by
  field_simp [hw, hc]
  ring

/-- **Exact Degree-6 Polynomial Taylor Expansion Identity**:
    For any `a0..a6, z0, dz : ℂ`, `∑_{k=0}^6 a_k (z0 + dz)^k` equals `∑_{j=0}^6 t_j dz^j`
    where `t_j` are the exact derivatives `(1/j!) p^(j)(z0)`! -/
theorem poly6_taylor_shift (a0 a1 a2 a3 a4 a5 a6 z0 dz : ℂ) :
    let t0 := a0 + a1 * z0 + a2 * z0 ^ 2 + a3 * z0 ^ 3 + a4 * z0 ^ 4 + a5 * z0 ^ 5 + a6 * z0 ^ 6
    let t1 := a1 + 2 * a2 * z0 + 3 * a3 * z0 ^ 2 + 4 * a4 * z0 ^ 3 + 5 * a5 * z0 ^ 4 + 6 * a6 * z0 ^ 5
    let t2 := a2 + 3 * a3 * z0 + 6 * a4 * z0 ^ 2 + 10 * a5 * z0 ^ 3 + 15 * a6 * z0 ^ 4
    let t3 := a3 + 4 * a4 * z0 + 10 * a5 * z0 ^ 2 + 20 * a6 * z0 ^ 3
    let t4 := a4 + 5 * a5 * z0 + 15 * a6 * z0 ^ 2
    let t5 := a5 + 6 * a6 * z0
    let t6 := a6
    a0 + a1 * (z0 + dz) + a2 * (z0 + dz) ^ 2 + a3 * (z0 + dz) ^ 3 +
      a4 * (z0 + dz) ^ 4 + a5 * (z0 + dz) ^ 5 + a6 * (z0 + dz) ^ 6 =
    t0 + t1 * dz + t2 * dz ^ 2 + t3 * dz ^ 3 + t4 * dz ^ 4 + t5 * dz ^ 5 + t6 * dz ^ 6 := by
  ring

end DualSmale
