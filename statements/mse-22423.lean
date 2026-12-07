import Mathlib

/-!
# A positive real r with r − 1/r = 5 is irrational

The question: prove that any positive real number `r` with `r − 1/r = 5` is irrational. `r² − 5r − 1 = 0` and `r > 5/2`, so `2r − 5 = √29`; a rational `r` would make `√29` rational.

Source: https://math.stackexchange.com/questions/22423
-/

namespace OMA.S_mse_22423

theorem main : ∀ r : ℝ, 0 < r → r - 1 / r = 5 → Irrational r := by
  sorry

end OMA.S_mse_22423
