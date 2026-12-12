import Mathlib

/-!
# The roots of x⁴ + 1 are (±1 ± i)/√2

The question: find the roots of `x⁴ + 1`. Stated over `ℂ`: `x⁴ + 1 = 0` if and only if `x` is one of `(√2/2)(1 + i)`, `(√2/2)(1 − i)`, `(√2/2)(−1 + i)`, `(√2/2)(−1 − i)`. With `t = √2/2`, `x⁴ + 1 = (x² − 2tx + 1)(x² + 2tx + 1)` since `4t² = 2`, and each quadratic splits over `ℂ`.

Source: https://math.stackexchange.com/questions/233999
-/

namespace OMA.S_mse_233999

theorem main : ∀ x : ℂ, x ^ 4 + 1 = 0 ↔ x = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) ∨ x = (Real.sqrt 2 : ℂ) / 2 * (1 - Complex.I) ∨ x = (Real.sqrt 2 : ℂ) / 2 * (-1 + Complex.I) ∨ x = (Real.sqrt 2 : ℂ) / 2 * (-1 - Complex.I) := by
  sorry

end OMA.S_mse_233999
