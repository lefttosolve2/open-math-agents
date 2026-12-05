import Mathlib

/-!
# The least n with 2(n + 5)² < n³ is 7, and the inequality holds for all n ≥ 7

The question asks to find the smallest `n ∈ ℕ` such that `2(n + 5)² < n³`, call it `n₀`, and show that `2(n + 5)² < n³` for all `n ≥ n₀`.
Here `n₀ = 7`.

Source: https://math.stackexchange.com/questions/62178
-/

namespace OMA.S_mse_62178

theorem main : IsLeast {n : ℕ | 2 * (n + 5) ^ 2 < n ^ 3} 7 ∧ ∀ n : ℕ, 7 ≤ n → 2 * (n + 5) ^ 2 < n ^ 3 := by
  sorry

end OMA.S_mse_62178
