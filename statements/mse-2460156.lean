import Mathlib

/-!
# n - 3 divides n^2 - 7n + 10 exactly for n = 1, 2, 4, 5

The question asks for all integers `n` such that `n² − 7n + 10` is divisible by `n − 3`.
Formalized here as: `n − 3 ∣ n² − 7n + 10` if and only if `n ∈ {1, 2, 4, 5}`.

Source: https://math.stackexchange.com/questions/2460156
-/

namespace OMA.S_mse_2460156

theorem main : ∀ n : ℤ, n - 3 ∣ n ^ 2 - 7 * n + 10 ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 := by
  sorry

end OMA.S_mse_2460156
