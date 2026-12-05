import Mathlib

/-!
# 1 + 2/(3n - 2) ≤ 3^(1/n) ≤ 1 + 2/n for positive integers n

The question asks to prove `1 + 2/(3n - 2) ≤ ⁿ√3 ≤ 1 + 2/n` for `n ∈ ℤ⁺`; `ⁿ√3` is written as the real power `3^(1/n)`.

Source: https://math.stackexchange.com/questions/748361
-/

namespace OMA.S_mse_748361

theorem main : ∀ n : ℕ, 1 ≤ n → 1 + 2 / (3 * (n : ℝ) - 2) ≤ (3 : ℝ) ^ ((1 : ℝ) / n) ∧ (3 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 + 2 / (n : ℝ) := by
  sorry

end OMA.S_mse_748361
