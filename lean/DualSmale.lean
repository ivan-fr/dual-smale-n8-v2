/-
  DualSmale.lean

  Root library module importing all 6 formalization modules for the Dual Smale Mean Value Conjecture:
    1. DualSmale.GraceWalshSzego      -- Laguerre polar derivative + Grace-Walsh-Szego on closed disks
    2. DualSmale.PolynomialReduction  -- Exact integer identities [420, -140, 70, -42, 28, -20, 15] / 105
    3. DualSmale.LocalMinimum         -- Universal strict local minimum (all n >= 3) + Stage 0 local ball (n = 8)
    4. DualSmale.DegreesUpToSeven     -- Real critical points (all n >= 2), full n <= 4, unit-circle n = 5, 6, 7
    5. DualSmale.EqualModulusEight    -- Circle-clique theorem (<= 5 points in [31, 145] deg) for equal-modulus n = 8
    6. DualSmale.IntervalSoundness    -- Soundness of every pruning & splitting rule in the outward-rounded Rust certifier
-/

import DualSmale.GraceWalshSzego
import DualSmale.PolynomialReduction
import DualSmale.LocalMinimum
import DualSmale.DegreesUpToSeven
import DualSmale.EqualModulusEight
import DualSmale.IntervalSoundness
