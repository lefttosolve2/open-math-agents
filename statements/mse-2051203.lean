import Mathlib

/-!
# eⁿ > (n + 1)ⁿ/n! for n ≥ 1

The question asks to show that `eⁿ > (n + 1)ⁿ/n!`.
Formalized here for natural `n ≥ 1`; at `n = 0` both sides equal `1`, so the strict inequality needs `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2051203
-/

namespace OMA.S_mse_2051203

theorem main : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) ^ n / (Nat.factorial n : ℝ) < Real.exp n := by
  sorry

end OMA.S_mse_2051203
