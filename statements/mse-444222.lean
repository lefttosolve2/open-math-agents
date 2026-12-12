import Mathlib

/-!
# 9 divides 4^n + 15n - 1

The question asks to prove that `9 ∣ 4^n + 15n - 1` for all `n ∈ ℕ`. Since `4^n ≥ 1`, natural-number subtraction is exact here.

Source: https://math.stackexchange.com/questions/444222
-/

namespace OMA.S_mse_444222

theorem main : ∀ n : ℕ, 9 ∣ 4 ^ n + 15 * n - 1 := by
  sorry

end OMA.S_mse_444222
