import Mathlib

/-!
# Max and min of log_2 a + log_2 b + log_2 c for a, b, c >= 1 with a + b + c = 4

The question asks for the maximum and minimum of `S = log_2 a + log_2 b + log_2 c` over `a, b, c ≥ 1` with `a + b + c = 4`.
Formalized here: the maximum is `3 log_2 (4/3)` (`IsGreatest`) and the minimum is `1` (`IsLeast`).

Source: https://math.stackexchange.com/questions/2357647
-/

namespace OMA.S_mse_2357647

theorem main : IsGreatest {s : ℝ | ∃ a b c : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = 4 ∧ s = Real.logb 2 a + Real.logb 2 b + Real.logb 2 c} (3 * Real.logb 2 (4 / 3)) ∧ IsLeast {s : ℝ | ∃ a b c : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = 4 ∧ s = Real.logb 2 a + Real.logb 2 b + Real.logb 2 c} 1 := by
  sorry

end OMA.S_mse_2357647
