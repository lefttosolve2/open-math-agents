import Mathlib

/-!
# (1 + 1/n)^(n+1) > e

The question: prove that `(1 + 1/n)^(n+1) > e`. Stated for every natural number `n ≥ 1`.

Source: https://math.stackexchange.com/questions/121076
-/

namespace OMA.S_mse_121076

theorem main : ∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℝ)) ^ (n + 1) > Real.exp 1 := by
  sorry

end OMA.S_mse_121076
