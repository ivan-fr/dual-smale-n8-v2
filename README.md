# Dual Smale Mean Value Conjecture for Degree $n = 8$ — 100% Pure Lean 4 Kernel Proof

**Author:** Ivan Besevic (ESIEE-IT, France) — `ivan.besevic@edu.esiee-it.fr` — ORCID [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)

Complete, unconditional, **100% pure Lean 4.36.0 kernel proof** of the **Dual Smale Mean Value Conjecture** stated directly for **all complex polynomials `P : ℂ[X]` of degree `8`**, together with strict uniqueness of the extremal family $P_8(z) = \frac{1 - (1 - c z)^8}{8 c}$ (bridging from arbitrary `Polynomial ℂ` via the Fundamental Theorem of Algebra `IsAlgClosed.splits` inside `DualSmale/PolynomialBridge.lean`, written once for general degree `n ≥ 2`):

```lean
theorem DualSmale.dual_smale_degree_8_polynomial (P : ℂ[X])
    (hdeg : P.natDegree = 8)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 8 ≤ ‖P.eval ζ / ζ‖

theorem DualSmale.dual_smale_degree_8_polynomial_strict (P : ℂ[X])
    (hdeg : P.natDegree = 8)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    (∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (1 : ℝ) / 8 < ‖P.eval ζ / ζ‖) ∨
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, P.eval z = (1 - (1 - c * z) ^ 8) / (8 * c))
```

Backed by the general all-degree (`n ≥ 2`) polynomial factorization bridge (`DualSmale.exists_invCrits_representation`) and the 7-tuple core theorem (`DualSmale.dual_smale_degree_8_complete`):

- **ZERO external Rust/C/Python verifiers** in the trusted computing base
- **ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`** (`Lean.ofReduceBool`)
- **Strictly standard axioms:** `[propext, Classical.choice, Quot.sound]`

> This repository is **Version 2** (100% pure Lean 4 kernel verification). The earlier Version 1 hybrid Lean 4 + outward-rounded Rust proof remains preserved separately in [`dual-smale-n8`](https://github.com/ivan-fr/dual-smale-n8) (and all 6 original Version 1 Lean modules are also preserved intact here).

## Key Mathematical Breakthroughs (12D → 4D, 579× Smaller Certificate)

| Metric | Version 1 (Hybrid Lean + Rust) | Version 2 (100% Pure Lean 4) |
|---|---|---|
| Trusted Computing Base | Lean 4 kernel + 1,525-line Rust binary | **Lean 4.36.0 kernel only** |
| Global Search Dimension | 12 real dims ($w_2,\dots,w_7 \in \overline{\mathbb{D}}^6$) | **4 real dims** ($(w_2, w_3) \in C_+ \times C_\pm$) |
| Arithmetic | IEEE-754 `f64` outward rounding + 4-ULP trig | **Exact native `Int` ($S = 2^{20}$), zero trig** |
| Stage 0 Analytic Ball | $\max(\|a-1\|, \|v-1\|) \le 1/100$ | **$\|a-1\| \le 1/20,\; \|v-1\| \le 1/4$** |
| Total Certificate Leaves | 6,852,609 nodes | **11,825 exact-`Int` leaves (579× reduction)** |
| Axioms | `[propext, Classical.choice, Quot.sound]` | **`[propext, Classical.choice, Quot.sound]`** |

1. **Two-Variable Simultaneous Grace–Walsh–Szegő Collapse (`DualSmale/TwoVarGWS.lean`)**: Fixing the three largest-reciprocal critical points $(1, w_2, w_3)$ and applying 4-variable GWS simultaneously to complex linear combinations $\alpha_1 Q_1 + \alpha_2 Q_2 + \alpha_3 Q_3$ on $\overline{D}(0, |w_3|)$ collapses the remaining four complex variables into a single univariate degree-4 polynomial.
2. **Expanded Stage 0 Analytic Ball + 2-Leaf Homotopy Closure (`DualSmale/Stage0Expanded.lean`, `DualSmale/CertSoundness.lean`)**: Proves $8|H_8(a, v)| > 1$ analytically on $|a-1| \le 1/20, |v-1| \le 1/4$ and closes the entire remaining region $|a-1| \le 1/20, |v| \le 1$ in just 2 leaves via affine homotopy and the strict Maximum Modulus Principle.
3. **Zero-Trigonometry Pythagorean Unit-Circle Covering & Schur–Cohn Engine (`DualSmale/SchurCohn.lean`, `DualSmale/CertEngine.lean`, `DualSmale/Grids.lean`)**: Five exact rational Pythagorean unit-circle grids (16, 32, 64, 128, 256 points), curvature-aware second-order tangent lower bounds, exact integer Schur–Cohn zero-freeness via clopen homotopy, and exact approximate-inverse defect Taylor bounds (`inv_approx_decomp`) for $Q_2, Q_3$.

## Pure-Kernel Certificate Breakdown

| Stage | Domain | Poly Leaves | Grid Evals | Lean 4 Module(s) |
|---|---|---:|---:|---|
| 0 | $\|a-1\| \le 1/20,\; \|v\| \le 1$ | 2 | 192 | `Stage0Expanded`, `Stage1Certs` |
| 1b | $\|w_k\| \le 183/200$ | 1 | 128 | `Stage1Certs` (`stage1b_cert`) |
| DC | $w_0 = w_1 = 1,\; w_2 \in C_+$ | 2 | 160 | `Stage1Certs` (`doubleCrit_cert`) |
| 1c | $w_1 \in \overline{\mathbb{D}} \setminus C_+,\; \|w_1-1\| > 1/20$ | 158 | 25,024 | `Stage1Certs` (`stage1c_cert`) |
| 2 | $(w_1, w_2) \in C_+ \times C_-$ | 211 | 15,424 | `Stage2Cert` (`stage2_cert`) |
| 3 | $(w_1, w_2) \in C_+ \times C_+$ | 11,451 | 602,336 | `Stage3Cert0..15` (33 balanced leaf files) |
| **Total** | **All of $(\mathbb{C} \setminus \{0\})^7$** | **11,825** | **643,264** | **`DualSmaleEightComplete` (100% PASS)** |

## Reproducing the Pure Lean 4 Verification

All 41 certificate modules import only `DualSmale.PureKernel` (**zero Mathlib dependency**, pure Lean `Init`), so the proof engine compiles in ~35 s on cached Mathlib and the 41 certificate modules verify all 643,264 grid-point evaluations directly inside the Lean 4.36.0 C++ kernel (`by decide +kernel`).

```bash
cd lean
lake exe cache get
lake build DualSmale
lake env lean check_axioms.lean
```

Verified output of `lake env lean check_axioms.lean`:
```text
'DualSmale.exists_invCrits_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_8_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_8_polynomial_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'DualSmale.dual_smale_degree_8_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(All 37 audited theorems — including the exact shifted expansion `n_mul_P1Form_shift` and all-$n$ strict local minimum `dual_smale_strict_local_minimum` connecting `universal_local_quadratic_lower_bound` directly to `P1Form n w`, alongside the degree-8 local ball `stage0_H8_wide_ball` used by the global $n=8$ proof — depend strictly on `[propext, Classical.choice, Quot.sound]`.)

No Rust compiler, Python interpreter, or external binary is required to verify the proof — `scripts/generate_all_certs.py` and `scripts/chunk_certs.py` are included purely for transparency showing how the exact-integer certificate ASTs were discovered.

## Paper

- **Version 2 (Pure Lean 4):** [`paper/Dual_Smale_Degree_Eight_v2.pdf`](paper/Dual_Smale_Degree_Eight_v2.pdf) ([LaTeX source](paper/Dual_Smale_Degree_Eight_v2.tex))
- **Version 1 (Preserved Hybrid Lean + Rust):** [`paper/Dual_Smale_Degree_Eight.pdf`](paper/Dual_Smale_Degree_Eight.pdf) ([LaTeX source](paper/Dual_Smale_Degree_Eight.tex))

## License

MIT License.
