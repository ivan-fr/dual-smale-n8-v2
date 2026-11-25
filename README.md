# Dual Smale Mean Value Conjecture for Degree $n = 8$

**Author:** Ivan Besevic (ESIEE-IT, France) — `ivan.besevic@edu.esiee-it.fr`

Complete, unconditional proof of the **Dual Smale Mean Value Conjecture** for all complex polynomials of degree $n = 8$ (breaking the prior world record of $n \le 7$, Hinkkanen–Kayumov–Khammatova 2025, where the minimal-modulus critical point strategy fails abruptly), together with strict uniqueness of the extremal polynomial $P_8(z) = \frac{1 - (1 - c z)^8}{8 c}$.

## Architecture

This repository contains two cleanly audited layers:

1. **Lean 4.36.0 Formalization** (`lean/DualSmale/`, 1,904 lines, 24 main theorems, **0 `sorry`**, **0 `native_decide`**, exact standard axioms `[propext, Classical.choice, Quot.sound]`):
   - `DualSmale/GraceWalshSzego.lean` — Self-contained proof of Laguerre's Polar Derivative Theorem and the Grace–Walsh–Szegő Coincidence Theorem on closed disks.
   - `DualSmale/PolynomialReduction.lean` — Exact integer-coefficient identities (`[420, -140, 70, -42, 28, -20, 15] / 105`) for $P(1)$, $G_8$, $H_8$, and $Q_j$.
   - `DualSmale/LocalMinimum.lean` — Universal second-order strict positivity theorem for all $n \ge 3$ and the explicit Stage 0 quantitative local ball $\max(|a-1|, |v-1|) \le 1/100$ for $H_8(a, v)$.
   - `DualSmale/DegreesUpToSeven.lean` — All-$n$ real-critical-point Dual Smale proof, full closed-disk proofs for $n \le 4$, and exact unit-circle sum-of-squares certificates for $n = 5, 6, 7$ (including the exact factorization $|42 G_7(e^{i\theta})|^2 - 36 = 14 u (2u - 1)^2 (12 u^2 + 4 u + 1)$).
   - `DualSmale/EqualModulusEight.lean` — Combinatorial Circle-Clique Theorem ($\le 5$ points in $[31^\circ, 145^\circ]$) ruling out equal-modulus counterexamples at $n = 8$.
   - `DualSmale/IntervalSoundness.lean` — Formal soundness of every directional projection, convex-combination, average, correlated-ratio Taylor remainder, and symmetric multiset binary splitting rule used by the Rust certifier.

2. **Outward-Rounded Exact-Integer Rust Certifier** (`verifier/src/`, 1,525 lines):
   - IEEE-754 `next_down`/`next_up` outward rounding (`interval.rs`) and polar rotated-rectangle enclosures (`PBox`) with zero unit-disk overhang.
   - Exact integer coefficients for $P(1)$, $G_8$, $H_8$, two-block GWS, and $Q_j$ (`bounds.rs`, zero quadrature floats).
   - Full certification of Stages 1a, 1b, 1c, 2, and 3 in **72.75 seconds** on 10 CPU cores (6,852,609 certified nodes/leaves).

3. **Paper** (`paper/Dual_Smale_Degree_Eight.tex` and compiled PDF).

## Reproducing the Verification

```bash
# 1. Verify all 24 Lean 4.36.0 theorems and check axioms
cd lean
lake exe cache get
lake build DualSmale
lake env lean check_axioms.lean

# 2. Run Rust unit tests and full outward-rounded degree-8 certification
cd ../verifier
cargo test --release
cargo run --release
```
