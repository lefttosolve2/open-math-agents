import Mathlib

/-!
# (3 + √5)ⁿ + (3 − √5)ⁿ is an integer

The question: prove by induction that `uₙ = (3 + √5)ⁿ + (3 − √5)ⁿ` is an integer. Stated for every natural `n`. Both `3 ± √5` are roots of `t² = 6t − 4`, so `uₙ₊₂ = 6uₙ₊₁ − 4uₙ` with `u₀ = 2`, `u₁ = 6`.

Source: https://math.stackexchange.com/questions/906584
-/

namespace OMA.S_mse_906584

theorem main : ∀ n : ℕ, ∃ m : ℤ, (3 + Real.sqrt 5) ^ n + (3 - Real.sqrt 5) ^ n = m := by
  sorry

end OMA.S_mse_906584
