import Mathlib

/-!
# There is C > 0 with n²/eⁿ ≤ C/n² for every n ≥ 1

The question: show there is a constant `C > 0` such that `n²/eⁿ ≤ C/n²` for every natural number `n` (taken as `n ≥ 1`). `C = 24` works, since `eⁿ ≥ n⁴/4!`.

Source: https://math.stackexchange.com/questions/2384797
-/

namespace OMA.S_mse_2384797

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 / Real.exp n ≤ C / (n : ℝ) ^ 2 := by
  sorry

end OMA.S_mse_2384797
