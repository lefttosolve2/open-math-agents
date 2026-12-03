import Mathlib

/-!
# |x^n|^(1/n) = |x|

The question asks whether `|x^n|^(1/n) = |x|`.
Formalized here: for real `x` and natural `n ≠ 0`, with real powers.

Source: https://math.stackexchange.com/questions/365457
-/

namespace OMA.S_mse_365457

theorem main : ∀ (x : ℝ) (n : ℕ), n ≠ 0 → |x ^ n| ^ ((n : ℝ)⁻¹) = |x| := by
  sorry

end OMA.S_mse_365457
