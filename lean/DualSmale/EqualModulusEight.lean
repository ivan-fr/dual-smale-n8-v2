/-
  DualSmale/EqualModulusEight.lean

  Pure combinatorial Circle-Clique Theorem + Equal-Modulus Dual Smale Theorem at degree n = 8:
  At most 5 angles on the circle R / 360 Z can have all pairwise circular distances in [31, 145]
  degrees. Since a degree-8 polynomial has 7 critical points, if all 7 critical points have
  equal modulus, it is impossible for all 7 ratios to fall simultaneously in [31, 145] deg.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace DualSmale

/-- Circular angular distance between two angles `a, b ∈ [0, 360)` (in degrees):
    `circDist a b = min |a - b| (360 - |a - b|)`. -/
def circDist (a b : ℝ) : ℝ :=
  min |a - b| (360 - |a - b|)

lemma circDist_symm (a b : ℝ) : circDist a b = circDist b a := by
  unfold circDist
  rw [abs_sub_comm]

lemma circDist_of_le {a b : ℝ} (hab : a ≤ b) :
    circDist a b = min (b - a) (360 - (b - a)) := by
  unfold circDist
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]

/-- Core cyclic gap impossibility lemma:
    Six nonnegative cyclic gaps `g0..g5` summing to `360`, each `≥ 31`, with `g5` maximal,
    cannot avoid the forbidden antipodal window `(145, 215)` on every contiguous arc sum! -/
private lemma cyclic_six_gaps_impossible {g0 g1 g2 g3 g4 g5 : ℝ}
    (hsum : g0 + g1 + g2 + g3 + g4 + g5 = 360)
    (h0 : 31 ≤ g0) (h1 : 31 ≤ g1) (h2 : 31 ≤ g2) (h3 : 31 ≤ g3) (h4 : 31 ≤ g4) (_h5 : 31 ≤ g5)
    (hmax0 : g0 ≤ g5) (hmax1 : g1 ≤ g5) (hmax2 : g2 ≤ g5) (hmax3 : g3 ≤ g5) (hmax4 : g4 ≤ g5)
    (ha5 : g5 ≤ 145 ∨ 215 ≤ g5)
    (h01 : g0 + g1 ≤ 145 ∨ 215 ≤ g0 + g1)
    (h12 : g1 + g2 ≤ 145 ∨ 215 ≤ g1 + g2)
    (h34 : g3 + g4 ≤ 145 ∨ 215 ≤ g3 + g4)
    (h45 : g4 + g5 ≤ 145 ∨ 215 ≤ g4 + g5)
    (h50 : g5 + g0 ≤ 145 ∨ 215 ≤ g5 + g0)
    (h012 : g0 + g1 + g2 ≤ 145 ∨ 215 ≤ g0 + g1 + g2)
    (h123 : g1 + g2 + g3 ≤ 145 ∨ 215 ≤ g1 + g2 + g3)
    (h234 : g2 + g3 + g4 ≤ 145 ∨ 215 ≤ g2 + g3 + g4) :
    False := by
  -- Step 1: g5 ≤ 145 (if g5 ≥ 215 then g0+g1+g2+g3+g4 ≤ 145, contradicting 5*31 = 155)
  have hg5 : g5 ≤ 145 := by rcases ha5 with h | h <;> linarith
  -- Step 2: Check h012 (g0+g1+g2 <= 145 vs >= 215)
  rcases h012 with hA | hA
  · -- g0 + g1 + g2 ≤ 145 => g3 + g4 + g5 ≥ 215!
    have h34_le : g3 + g4 ≤ 145 := by rcases h34 with h | h <;> linarith
    rcases h234 with hB | hB
    · -- g0+g1+g2 ≤ 145 AND g2+g3+g4 ≤ 145 => g5 ≥ 101.
      -- Splitting on h45, h50, and h123 closes every branch linearly!
      rcases h45 with hF | hF <;> rcases h50 with hG | hG <;> rcases h123 with hC | hC <;> linarith
    · rcases h123 with hC | hC <;> linarith
  · -- g0 + g1 + g2 ≥ 215 => g3 + g4 + g5 ≤ 145 => g5 ≤ 83!
    have h01_le : g0 + g1 ≤ 145 := by rcases h01 with h | h <;> linarith
    have h12_le : g1 + g2 ≤ 145 := by rcases h12 with h | h <;> linarith
    rcases h123 with hC | hC <;> linarith

/-- **Circle-Clique Theorem (Elementary Pure Arithmetic)**:
    There do NOT exist 6 sorted angles `0 ≤ θ_0 < θ_1 < θ_2 < θ_3 < θ_4 < θ_5 < 360`
    such that every distinct pair `(θ_i, θ_j)` has circular distance in `[31, 145]`! -/
theorem circle_clique_no_six (θ : Fin 6 → ℝ)
    (_h_nonneg : 0 ≤ θ 0)
    (_h_lt : θ 5 < 360)
    (h_mono : ∀ i j : Fin 6, i < j → θ i < θ j)
    (h_pair : ∀ i j : Fin 6, i ≠ j → 31 ≤ circDist (θ i) (θ j) ∧ circDist (θ i) (θ j) ≤ 145) :
    False := by
  -- Define the 6 cyclic gaps d0..d5
  set d0 := θ 1 - θ 0
  set d1 := θ 2 - θ 1
  set d2 := θ 3 - θ 2
  set d3 := θ 4 - θ 3
  set d4 := θ 5 - θ 4
  set d5 := 360 + θ 0 - θ 5
  have hsum : d0 + d1 + d2 + d3 + d4 + d5 = 360 := by dsimp [d0, d1, d2, d3, d4, d5]; ring
  -- Helper: any ordered pair difference θ j - θ i avoids (145, 215) and lies in [31, 329]
  have hgap : ∀ i j : Fin 6, i < j →
      (31 ≤ θ j - θ i ∧ θ j - θ i ≤ 145) ∨ (215 ≤ θ j - θ i ∧ θ j - θ i ≤ 329) := by
    intro i j hij
    have hle : θ i ≤ θ j := le_of_lt (h_mono i j hij)
    have hp := h_pair i j (ne_of_lt hij)
    rw [circDist_of_le hle] at hp
    by_cases h180 : θ j - θ i ≤ 180
    · left; rw [min_eq_left (by linarith)] at hp; exact hp
    · right; rw [min_eq_right (by linarith)] at hp; exact ⟨by linarith, by linarith⟩
  have hd_ge : 31 ≤ d0 ∧ 31 ≤ d1 ∧ 31 ≤ d2 ∧ 31 ≤ d3 ∧ 31 ≤ d4 ∧ 31 ≤ d5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hgap 0 1 (by decide) with h | h <;> linarith
    · rcases hgap 1 2 (by decide) with h | h <;> linarith
    · rcases hgap 2 3 (by decide) with h | h <;> linarith
    · rcases hgap 3 4 (by decide) with h | h <;> linarith
    · rcases hgap 4 5 (by decide) with h | h <;> linarith
    · rcases hgap 0 5 (by decide) with h | h <;> linarith
  -- Every 1-, 2-, and 3-gap contiguous cyclic arc avoids (145, 215)!
  have ha0 : d0 ≤ 145 ∨ 215 ≤ d0 := by rcases hgap 0 1 (by decide) with h | h <;> [left; right] <;> linarith
  have ha1 : d1 ≤ 145 ∨ 215 ≤ d1 := by rcases hgap 1 2 (by decide) with h | h <;> [left; right] <;> linarith
  have ha2 : d2 ≤ 145 ∨ 215 ≤ d2 := by rcases hgap 2 3 (by decide) with h | h <;> [left; right] <;> linarith
  have ha3 : d3 ≤ 145 ∨ 215 ≤ d3 := by rcases hgap 3 4 (by decide) with h | h <;> [left; right] <;> linarith
  have ha4 : d4 ≤ 145 ∨ 215 ≤ d4 := by rcases hgap 4 5 (by decide) with h | h <;> [left; right] <;> linarith
  have ha5 : d5 ≤ 145 ∨ 215 ≤ d5 := by rcases hgap 0 5 (by decide) with h | h <;> [right; left] <;> linarith
  have h01 : d0 + d1 ≤ 145 ∨ 215 ≤ d0 + d1 := by rcases hgap 0 2 (by decide) with h | h <;> [left; right] <;> linarith
  have h12 : d1 + d2 ≤ 145 ∨ 215 ≤ d1 + d2 := by rcases hgap 1 3 (by decide) with h | h <;> [left; right] <;> linarith
  have h23 : d2 + d3 ≤ 145 ∨ 215 ≤ d2 + d3 := by rcases hgap 2 4 (by decide) with h | h <;> [left; right] <;> linarith
  have h34 : d3 + d4 ≤ 145 ∨ 215 ≤ d3 + d4 := by rcases hgap 3 5 (by decide) with h | h <;> [left; right] <;> linarith
  have h45 : d4 + d5 ≤ 145 ∨ 215 ≤ d4 + d5 := by rcases hgap 0 4 (by decide) with h | h <;> [right; left] <;> linarith
  have h50 : d5 + d0 ≤ 145 ∨ 215 ≤ d5 + d0 := by rcases hgap 1 5 (by decide) with h | h <;> [right; left] <;> linarith
  have h012 : d0 + d1 + d2 ≤ 145 ∨ 215 ≤ d0 + d1 + d2 := by rcases hgap 0 3 (by decide) with h | h <;> [left; right] <;> linarith
  have h123 : d1 + d2 + d3 ≤ 145 ∨ 215 ≤ d1 + d2 + d3 := by rcases hgap 1 4 (by decide) with h | h <;> [left; right] <;> linarith
  have h234 : d2 + d3 + d4 ≤ 145 ∨ 215 ≤ d2 + d3 + d4 := by rcases hgap 2 5 (by decide) with h | h <;> [left; right] <;> linarith
  have h345 : d3 + d4 + d5 ≤ 145 ∨ 215 ≤ d3 + d4 + d5 := by rcases h012 with h | h <;> [right; left] <;> linarith
  have h450 : d4 + d5 + d0 ≤ 145 ∨ 215 ≤ d4 + d5 + d0 := by rcases h123 with h | h <;> [right; left] <;> linarith
  have h501 : d5 + d0 + d1 ≤ 145 ∨ 215 ≤ d5 + d0 + d1 := by rcases h234 with h | h <;> [right; left] <;> linarith
  -- One of the 6 gaps is maximal; apply cyclic_six_gaps_impossible to the corresponding cyclic shift!
  let ds : Fin 6 → ℝ := ![d0, d1, d2, d3, d4, d5]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) ds Finset.univ_nonempty
  fin_cases k
  · exact cyclic_six_gaps_impossible (by linarith) hd_ge.2.1 hd_ge.2.2.1 hd_ge.2.2.2.1 hd_ge.2.2.2.2.1 hd_ge.2.2.2.2.2 hd_ge.1
      (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _)) (hk 5 (Finset.mem_univ _))
      ha0 h12 h23 h45 h50 h01 h123 h234 h345
  · exact cyclic_six_gaps_impossible (by linarith) hd_ge.2.2.1 hd_ge.2.2.2.1 hd_ge.2.2.2.2.1 hd_ge.2.2.2.2.2 hd_ge.1 hd_ge.2.1
      (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _)) (hk 5 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _))
      ha1 h23 h34 h50 h01 h12 h234 h345 h450
  · exact cyclic_six_gaps_impossible (by linarith) hd_ge.2.2.2.1 hd_ge.2.2.2.2.1 hd_ge.2.2.2.2.2 hd_ge.1 hd_ge.2.1 hd_ge.2.2.1
      (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _)) (hk 5 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _))
      ha2 h34 h45 h01 h12 h23 h345 h450 h501
  · exact cyclic_six_gaps_impossible (by linarith) hd_ge.2.2.2.2.1 hd_ge.2.2.2.2.2 hd_ge.1 hd_ge.2.1 hd_ge.2.2.1 hd_ge.2.2.2.1
      (hk 4 (Finset.mem_univ _)) (hk 5 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _))
      ha3 h45 h50 h12 h23 h34 h450 h501 h012
  · exact cyclic_six_gaps_impossible (by linarith) hd_ge.2.2.2.2.2 hd_ge.1 hd_ge.2.1 hd_ge.2.2.1 hd_ge.2.2.2.1 hd_ge.2.2.2.2.1
      (hk 5 (Finset.mem_univ _)) (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _))
      ha4 h50 h01 h23 h34 h45 h501 h012 h123
  · exact cyclic_six_gaps_impossible hsum hd_ge.1 hd_ge.2.1 hd_ge.2.2.1 hd_ge.2.2.2.1 hd_ge.2.2.2.2.1 hd_ge.2.2.2.2.2
      (hk 0 (Finset.mem_univ _)) (hk 1 (Finset.mem_univ _)) (hk 2 (Finset.mem_univ _)) (hk 3 (Finset.mem_univ _)) (hk 4 (Finset.mem_univ _))
      ha5 h01 h12 h34 h45 h50 h012 h123 h234

/-- **Corollary (7-Point Equal-Modulus Impossibility for Degree `n = 8`)**:
    There do NOT exist 7 sorted angles `0 ≤ θ_0 < ... < θ_6 < 360` with all pairwise
    circular distances in `[31, 145]` degrees! -/
theorem circle_clique_no_seven (θ : Fin 7 → ℝ)
    (h_nonneg : 0 ≤ θ 0)
    (h_lt : θ 6 < 360)
    (h_mono : ∀ i j : Fin 7, i < j → θ i < θ j)
    (h_pair : ∀ i j : Fin 7, i ≠ j → 31 ≤ circDist (θ i) (θ j) ∧ circDist (θ i) (θ j) ≤ 145) :
    False := by
  apply circle_clique_no_six (fun i : Fin 6 => θ i.castSucc)
  · exact h_nonneg
  · exact lt_trans (h_mono ⟨5, by omega⟩ ⟨6, by omega⟩ (by decide)) h_lt
  · intro i j hij
    exact h_mono i.castSucc j.castSucc hij
  · intro i j hij
    exact h_pair i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective 6 h))

end DualSmale
