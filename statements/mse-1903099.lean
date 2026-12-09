import Mathlib

/-!
# (2 + √3)ⁿ + (2 − √3)ⁿ is an integer

The question: why is `(2 + √3)ⁿ + (2 − √3)ⁿ` an integer? Stated for every natural `n`. Both `2 ± √3` are roots of `t² = 4t − 1`, so the sums `aₙ` satisfy `aₙ₊₂ = 4aₙ₊₁ − aₙ` with `a₀ = 2`, `a₁ = 4`.

Source: https://math.stackexchange.com/questions/1903099
-/

namespace OMA.S_mse_1903099

theorem main : ∀ n : ℕ, ∃ m : ℤ, (2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n = m := by
  sorry

end OMA.S_mse_1903099
