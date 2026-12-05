import Mathlib

/-!
# ln((n + 1)/n) ≤ 2/(n + 1) for positive integers n

The question asks to prove `ln((n + 1)/n) ≤ 2/(n + 1)` for all `n ∈ ℕ⁺`.

Source: https://math.stackexchange.com/questions/2364834
-/

namespace OMA.S_mse_2364834

theorem main : ∀ n : ℕ, 1 ≤ n → Real.log (((n : ℝ) + 1) / n) ≤ 2 / ((n : ℝ) + 1) := by
  sorry

end OMA.S_mse_2364834
