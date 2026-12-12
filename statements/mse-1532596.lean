import Mathlib

/-!
# For triangular n, 8n^2, 8n^2 + 1, 8n^2 + 2 are sums of two squares

The question asks to show that if `n` is a triangular number, then each of `8n^2`, `8n^2 + 1`, `8n^2 + 2` is a sum of two squares. A triangular number is written as `2n = t(t + 1)`.

Source: https://math.stackexchange.com/questions/1532596
-/

namespace OMA.S_mse_1532596

theorem main : ∀ n t : ℤ, 2 * n = t * (t + 1) → (∃ a b : ℤ, 8 * n ^ 2 = a ^ 2 + b ^ 2) ∧ (∃ a b : ℤ, 8 * n ^ 2 + 1 = a ^ 2 + b ^ 2) ∧ (∃ a b : ℤ, 8 * n ^ 2 + 2 = a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_1532596
