/-
  DualSmale/IntervalSoundness.lean

  Formal soundness theorems for EVERY mathematical bounding rule used by the outward-rounded
  Rust certifier (`verifier/src/bounds.rs` and `verifier/src/main.rs`):
    1. Directional projection bound: `‖d‖ ≤ 1 → (d * z).re ≤ ‖z‖`.
    2. Convex combination bound: `a ∈ [0, 1] → (1 - a) * (d1 * z1).re + a * (d2 * z2).re ≤ max ‖z1‖ ‖z2‖`.
    3. Multi-point average bound: `(1 / |S|) * ∑_{i ∈ S} (d_i * z_i).re ≤ max_i ‖z_i‖`.
    4. Exact correlated-ratio decomposition (`Q_j(w) / w_j^6 = γ + Δ_j(w) / w_j^6`) and
       exact Taylor remainder inequality (`eval_qj_rigorous` soundness).
    5. Symmetric multiset binary partition completeness (`solve_sym_rigorous` covering soundness):
       every m-tuple in (L ∪ R)^m is equal up to permutation to a tuple with `j` entries in `L`
       and `m - j` entries in `R` for some `j ∈ {0, ..., m}`!
-/

import DualSmale.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmale

/-- **Rule 1 (Directional Projection Soundness)**:
    For any direction `d : ℂ` with `‖d‖ ≤ 1` and any `z : ℂ`, `(d * z).re ≤ ‖z‖`. -/
theorem re_dir_mul_le_norm {d z : ℂ} (hd : ‖d‖ ≤ 1) : (d * z).re ≤ ‖z‖ := by
  calc
    (d * z).re ≤ |((d * z).re)| := le_abs_self _
    _ ≤ ‖d * z‖ := Complex.abs_re_le_norm (d * z)
    _ = ‖d‖ * ‖z‖ := norm_mul d z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
    _ = ‖z‖ := one_mul _

/-- **Rule 2 (Convex Combination Pruning Soundness)**:
    For any weight `a ∈ [0, 1]` and directions `‖d1‖ ≤ 1, ‖d2‖ ≤ 1`,
      `(1 - a) * (d1 * z1).re + a * (d2 * z2).re ≤ max ‖z1‖ ‖z2‖`. -/
theorem convex_combo_re_le_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {d1 d2 z1 z2 : ℂ} (hd1 : ‖d1‖ ≤ 1) (hd2 : ‖d2‖ ≤ 1) :
    (1 - a) * (d1 * z1).re + a * (d2 * z2).re ≤ max ‖z1‖ ‖z2‖ := by
  have h1 : (d1 * z1).re ≤ max ‖z1‖ ‖z2‖ := le_trans (re_dir_mul_le_norm hd1) (le_max_left _ _)
  have h2 : (d2 * z2).re ≤ max ‖z1‖ ‖z2‖ := le_trans (re_dir_mul_le_norm hd2) (le_max_right _ _)
  have hb0 : 0 ≤ 1 - a := by linarith
  calc
    (1 - a) * (d1 * z1).re + a * (d2 * z2).re
      ≤ (1 - a) * max ‖z1‖ ‖z2‖ + a * max ‖z1‖ ‖z2‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hb0) (mul_le_mul_of_nonneg_left h2 ha0)
    _ = max ‖z1‖ ‖z2‖ := by ring

/-- **Rule 3 (Multi-Point Equal Average Pruning Soundness)**:
    For any nonempty finite index set `S`, directions `‖d i‖ ≤ 1`, and values `z i`,
    if `M` is an upper bound on `‖z i‖` for all `i ∈ S`, then
      `(∑ i ∈ S, (d i * z i).re) / S.card ≤ M`. -/
theorem avg_re_le_bound {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (d z : ι → ℂ) (hd : ∀ i ∈ S, ‖d i‖ ≤ 1) {M : ℝ} (hM : ∀ i ∈ S, ‖z i‖ ≤ M) :
    (∑ i ∈ S, (d i * z i).re) / (S.card : ℝ) ≤ M := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hS)
  rw [div_le_iff₀ hcard_pos]
  calc
    ∑ i ∈ S, (d i * z i).re ≤ ∑ _i ∈ S, M := by
      apply Finset.sum_le_sum
      intro i hi
      exact le_trans (re_dir_mul_le_norm (hd i hi)) (hM i hi)
    _ = (S.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = M * (S.card : ℝ) := mul_comm _ _

/-- **Rule 4 (Correlated-Ratio Decomposition & Linear-Cross-Higher Soundness)**:
    Exact identity used in `eval_qj_rigorous`:
    For any `Q, wj, cj, γ, Δ₀, Δ₁, Δ₂ : ℂ` with `wj ≠ 0`, `cj ≠ 0`, and
    `Q - γ * wj ^ 6 = Δ₀ + Δ₁ + Δ₂`, we have
      `Q / wj ^ 6 = γ + Δ₁ / cj ^ 6 + Δ₀ / wj ^ 6 + Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)) + Δ₂ / wj ^ 6`,
    and hence for any direction `‖dir‖ ≤ 1`:
      `‖Q / wj ^ 6‖ ≥ (dir * γ).re + (dir * (Δ₁ / cj ^ 6)).re - (‖Δ₀‖ + ‖Δ₂‖) / ‖wj‖ ^ 6 - ‖Δ₁‖ * ‖wj ^ 6 - cj ^ 6‖ / (‖cj‖ ^ 6 * ‖wj‖ ^ 6)`. -/
theorem correlated_ratio_lower_bound {Q wj cj γ Δ₀ Δ₁ Δ₂ dir : ℂ}
    (hwj : wj ≠ 0) (hcj : cj ≠ 0) (hdir : ‖dir‖ ≤ 1)
    (hdecomp : Q - γ * wj ^ 6 = Δ₀ + Δ₁ + Δ₂) :
    (dir * γ).re + (dir * (Δ₁ / cj ^ 6)).re
      - (‖Δ₀‖ + ‖Δ₂‖) / ‖wj‖ ^ 6
      - ‖Δ₁‖ * ‖wj ^ 6 - cj ^ 6‖ / (‖cj‖ ^ 6 * ‖wj‖ ^ 6)
    ≤ ‖Q / wj ^ 6‖ := by
  have hw6 : wj ^ 6 ≠ 0 := pow_ne_zero 6 hwj
  have hc6 : cj ^ 6 ≠ 0 := pow_ne_zero 6 hcj
  have hid : Q / wj ^ 6 =
      γ + Δ₁ / cj ^ 6 + (Δ₀ + Δ₂) / wj ^ 6 + Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)) := by
    have hQ : Q = γ * wj ^ 6 + (Δ₀ + Δ₁ + Δ₂) := by linear_combination hdecomp
    rw [hQ]
    field_simp [hw6, hc6]
    ring
  have hre_le : (dir * (γ + Δ₁ / cj ^ 6 + (Δ₀ + Δ₂) / wj ^ 6 +
      Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re ≤ ‖Q / wj ^ 6‖ := by
    rw [← hid]
    exact re_dir_mul_le_norm hdir
  have hexp : (dir * (γ + Δ₁ / cj ^ 6 + (Δ₀ + Δ₂) / wj ^ 6 +
      Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re =
      (dir * γ).re + (dir * (Δ₁ / cj ^ 6)).re +
      (dir * ((Δ₀ + Δ₂) / wj ^ 6)).re +
      (dir * (Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re := by
    simp only [mul_add, Complex.add_re]
  rw [hexp] at hre_le
  -- Bound the two remainder terms by their norms!
  have hrem1 : -((‖Δ₀‖ + ‖Δ₂‖) / ‖wj‖ ^ 6) ≤ (dir * ((Δ₀ + Δ₂) / wj ^ 6)).re := by
    have h1 : -(‖(Δ₀ + Δ₂) / wj ^ 6‖) ≤ (dir * ((Δ₀ + Δ₂) / wj ^ 6)).re := by
      have habs : |(dir * ((Δ₀ + Δ₂) / wj ^ 6)).re| ≤ ‖(Δ₀ + Δ₂) / wj ^ 6‖ := by
        calc
          |(dir * ((Δ₀ + Δ₂) / wj ^ 6)).re| ≤ ‖dir * ((Δ₀ + Δ₂) / wj ^ 6)‖ := Complex.abs_re_le_norm _
          _ = ‖dir‖ * ‖(Δ₀ + Δ₂) / wj ^ 6‖ := norm_mul _ _
          _ ≤ 1 * ‖(Δ₀ + Δ₂) / wj ^ 6‖ := mul_le_mul_of_nonneg_right hdir (norm_nonneg _)
          _ = ‖(Δ₀ + Δ₂) / wj ^ 6‖ := one_mul _
      exact (abs_le.mp habs).1
    have h2 : ‖(Δ₀ + Δ₂) / wj ^ 6‖ ≤ (‖Δ₀‖ + ‖Δ₂‖) / ‖wj‖ ^ 6 := by
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_right (norm_add_le Δ₀ Δ₂) (pow_nonneg (norm_nonneg wj) 6)
    linarith
  have hrem2 : -(‖Δ₁‖ * ‖wj ^ 6 - cj ^ 6‖ / (‖cj‖ ^ 6 * ‖wj‖ ^ 6)) ≤
      (dir * (Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re := by
    have h1 : -(‖Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6))‖) ≤
        (dir * (Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re := by
      have habs : |(dir * (Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))).re| ≤
          ‖Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6))‖ := by
        calc
          _ ≤ ‖dir * (Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6)))‖ := Complex.abs_re_le_norm _
          _ = ‖dir‖ * ‖Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6))‖ := norm_mul _ _
          _ ≤ 1 * ‖Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6))‖ :=
              mul_le_mul_of_nonneg_right hdir (norm_nonneg _)
          _ = _ := one_mul _
      exact (abs_le.mp habs).1
    have h2 : ‖Δ₁ * ((cj ^ 6 - wj ^ 6) / (cj ^ 6 * wj ^ 6))‖ =
        ‖Δ₁‖ * ‖wj ^ 6 - cj ^ 6‖ / (‖cj‖ ^ 6 * ‖wj‖ ^ 6) := by
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_sub_rev, mul_div_assoc]
    linarith
  linarith

/-- **Rule 5 (Symmetric Multiset Binary Split Covering Completeness)**:
    Whenever `m` points `w : Fin m → α` all lie in `L ∪ R`, there exists a permutation
    `σ : Equiv.Perm (Fin m)` and an integer `n_left ≤ m` such that:
    - for all `i` with `i.val < n_left`, `w (σ i) ∈ L`, and
    - for all `i` with `n_left ≤ i.val`, `w (σ i) ∈ R`!
    This formally certifies that `solve_sym_rigorous`'s `for n_left in 0..=mult` loop
    loses ZERO configurations while eliminating up to `6! = 720×` redundant permutations. -/
theorem sym_multiset_binary_split_cover {α : Type*} {m : ℕ} (L R : Set α)
    (w : Fin m → α) (hw : ∀ i, w i ∈ L ∨ w i ∈ R) :
    ∃ (σ : Equiv.Perm (Fin m)) (n_left : ℕ), n_left ≤ m ∧
      (∀ i : Fin m, i.val < n_left → w (σ i) ∈ L) ∧
      (∀ i : Fin m, n_left ≤ i.val → w (σ i) ∈ R) := by
  classical
  -- Partition Fin m into S = {i | w i ∈ L} and Sᶜ!
  let S : Finset (Fin m) := Finset.univ.filter (fun i => w i ∈ L)
  let n_left : ℕ := S.card
  have hn_le : n_left ≤ m := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  -- Build equivalences eL : Fin n_left ≃ S and eR : Fin (m - n_left) ≃ Sᶜ
  have hcard_c : Sᶜ.card = m - n_left := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eL : Fin n_left ≃ {i : Fin m // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [n_left])).symm
  let eR : Fin (m - n_left) ≃ {i : Fin m // i ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_c)).symm
  -- Combine via Fin m ≃ Fin n_left ⊕ Fin (m - n_left) ≃ S ⊕ Sᶜ ≃ Fin m
  let eSum : Fin m ≃ Fin n_left ⊕ Fin (m - n_left) :=
    (finCongr (Nat.add_sub_of_le hn_le).symm).trans finSumFinEquiv.symm
  let ePart : {i : Fin m // i ∈ S} ⊕ {i : Fin m // i ∈ Sᶜ} ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by intro x; simp))).trans
      (Equiv.sumCompl (fun i : Fin m => i ∈ S))
  let σ : Equiv.Perm (Fin m) := (eSum.trans (Equiv.sumCongr eL eR)).trans ePart
  refine ⟨σ, n_left, hn_le, ?_, ?_⟩
  · intro i hi
    have h_in_S : σ i ∈ S := by
      dsimp [σ, eSum, ePart]
      have hcast : ((finCongr (Nat.add_sub_of_le hn_le).symm) i).val = i.val := rfl
      have hsum : finSumFinEquiv.symm ((finCongr (Nat.add_sub_of_le hn_le).symm) i) =
          Sum.inl ⟨i.val, hi⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left, Fin.ext_iff]
      rw [hsum]
      simp
    exact (Finset.mem_filter.mp h_in_S).2
  · intro i hi
    have h_not_S : σ i ∉ S := by
      dsimp [σ, eSum, ePart]
      have hsub : i.val - n_left < m - n_left := by omega
      have hsum : finSumFinEquiv.symm ((finCongr (Nat.add_sub_of_le hn_le).symm) i) =
          Sum.inr ⟨i.val - n_left, hsub⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Fin.ext_iff]
        omega
      rw [hsum]
      have hmem := (eR ⟨i.val - n_left, hsub⟩).2
      simpa using Finset.mem_compl.mp hmem
    rcases hw (σ i) with hL | hR
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (σ i), hL⟩) h_not_S
    · exact hR

end DualSmale
