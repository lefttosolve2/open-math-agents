import Mathlib

/-!
# 0 ≤ ab² - ba² ≤ 1/4 for 0 ≤ a ≤ b ≤ 1

The question asks: let `a, b` be real numbers with `0 ≤ a ≤ b ≤ 1`. Prove `0 ≤ ab^2 - ba^2 ≤ 1/4`.
Formalized here over the reals.

Source: https://math.stackexchange.com/questions/1587005
-/

namespace OMA.S_mse_1587005

theorem main : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ a * b ^ 2 - b * a ^ 2 ∧ a * b ^ 2 - b * a ^ 2 ≤ 1 / 4 := by
  sorry

end OMA.S_mse_1587005
