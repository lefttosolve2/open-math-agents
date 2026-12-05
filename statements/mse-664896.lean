import Mathlib

/-!
# If 5n + 1 and 7n + 1 are both perfect squares then 24 ∣ n

The question asks to show that if `n` is a positive integer such that both `5n + 1` and `7n + 1` are perfect squares, then `n` is divisible by `24`.

Source: https://math.stackexchange.com/questions/664896
-/

namespace OMA.S_mse_664896

theorem main : ∀ n : ℕ, 0 < n → (∃ a : ℕ, 5 * n + 1 = a ^ 2) → (∃ b : ℕ, 7 * n + 1 = b ^ 2) → 24 ∣ n := by
  sorry

end OMA.S_mse_664896
