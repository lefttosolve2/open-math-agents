import Mathlib

/-!
# x ↦ x² is uniformly continuous on ℕ

The question: prove that `f(x) = x²` is uniformly continuous on `ℕ` (with the usual distance of `ℝ`). For any `ε > 0` take `δ = 1/2`: distinct naturals are at distance at least `1`, so `|m − n| < 1/2` forces `m = n`.

Source: https://math.stackexchange.com/questions/1102207
-/

namespace OMA.S_mse_1102207

theorem main : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m n : ℕ, |(m : ℝ) - n| < δ → |(m : ℝ) ^ 2 - (n : ℝ) ^ 2| < ε := by
  sorry

end OMA.S_mse_1102207
