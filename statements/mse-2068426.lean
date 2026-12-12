import Mathlib

/-!
# n³ < 3ⁿ for n ≥ 4

The question: prove by induction that `n³ < 3ⁿ` for all `n ≥ 4`.

Source: https://math.stackexchange.com/questions/2068426
-/

namespace OMA.S_mse_2068426

theorem main : ∀ n : ℕ, 4 ≤ n → n ^ 3 < 3 ^ n := by
  sorry

end OMA.S_mse_2068426
