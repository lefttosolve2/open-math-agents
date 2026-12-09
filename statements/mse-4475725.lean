import Mathlib

/-!
# 0 ≤ a ≤ b ≤ c, b > 0 ⟹ 2√(a/c) ≤ b/c + a/b ≤ 1 + a/c

The question asks: given `0 ≤ a ≤ b ≤ c` and `b > 0`, prove that `2√(a/c) ≤ b/c + a/b ≤ 1 + a/c`.

Source: https://math.stackexchange.com/questions/4475725
-/

namespace OMA.S_mse_4475725

theorem main : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → 0 < b → 2 * Real.sqrt (a / c) ≤ b / c + a / b ∧ b / c + a / b ≤ 1 + a / c := by
  sorry

end OMA.S_mse_4475725
