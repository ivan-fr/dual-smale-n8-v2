/-
  DualSmale.lean

  Root library module importing the complete 100% pure Lean 4.36.0 proof of the
  Dual Smale Mean Value Conjecture for degree n = 8 (zero external verifiers,
  zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

  Preserved Version 1 analytic & foundation modules:
    1. DualSmale.GraceWalshSzego        -- Laguerre polar derivative + Grace-Walsh-Szego on closed disks
    2. DualSmale.PolynomialReduction    -- Exact integer identities [420, -140, 70, -42, 28, -20, 15] / 105
    3. DualSmale.LocalMinimum           -- Universal strict local minimum (all n >= 3) + Stage 0 ball (1/100)
    4. DualSmale.DegreesUpToSeven       -- Real critical points (all n >= 2), full n <= 4, unit-circle n = 5, 6, 7
    5. DualSmale.EqualModulusEight      -- Circle-clique theorem (<= 5 points in [31, 145] deg) for equal-modulus n = 8
    6. DualSmale.IntervalSoundness      -- Soundness of Version 1 outward-rounded pruning & splitting rules

  Version 2 100% pure Lean 4.36.0 kernel verification modules:
    7. DualSmale.SchurCohn              -- Minimum modulus, clopen homotopy, Schur-Cohn deg 1..6, arc tangent
    8. DualSmale.Stage0Expanded         -- Expanded analytic Stage 0 ball (|a-1| <= 1/20, |v-1| <= 1/4)
    9. DualSmale.TwoVarGWS              -- Scale/conj/perm invariance, Q1/Q2/Q3, 2-variable GWS collapse
   10. DualSmale.CertEngine             -- Universal exact-Int unit-circle & perturbation engine + soundness
   11. DualSmale.Grids                  -- 5 verified zero-trig Pythagorean unit-circle grids (16..256 pts)
   12. DualSmale.CertWrappers           -- Computable stage checkers & inductive certificate trees
   13. DualSmale.TreeCombine            -- O(1) pure-kernel tree combiner lemmas
   14. DualSmale.CertSoundness          -- Formal soundness for Stage 0, Stage 1b, Double-crit, Stage 1c
   15. DualSmale.TwoVarSoundness        -- Formal soundness for buildP1Int, buildP2Int, Stages 2 & 3
   16. DualSmale.DualSmaleEightComplete -- Grand unconditional theorem `dual_smale_degree_8_complete`
                                           (imports all 11,825 pure-kernel certificate leaves)
   17. DualSmale.PolynomialBridge       -- General all-n FTA factorization bridge (`Polynomial ℂ` ->
                                           `polyFromInvCrits`) & end-to-end polynomial theorem
                                           `dual_smale_degree_8_polynomial` / `_strict`
-/

import DualSmale.GraceWalshSzego
import DualSmale.PolynomialReduction
import DualSmale.LocalMinimum
import DualSmale.DegreesUpToSeven
import DualSmale.EqualModulusEight
import DualSmale.IntervalSoundness
import DualSmale.SchurCohn
import DualSmale.Stage0Expanded
import DualSmale.TwoVarGWS
import DualSmale.CertEngine
import DualSmale.Grids
import DualSmale.CertWrappers
import DualSmale.TreeCombine
import DualSmale.CertSoundness
import DualSmale.TwoVarSoundness
import DualSmale.DualSmaleEightComplete
import DualSmale.PolynomialBridge
