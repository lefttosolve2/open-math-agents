import Mathlib

/-!
# xⁿ − 1 ≥ (x − 1)ⁿ for x ≥ 1 and n ≥ 1

The question: prove `xⁿ − 1 ≥ (x − 1)ⁿ` for every natural `n` and every `x ≥ 1`. Here the naturals start at `1` (for `n = 0` the claim reads `0 ≥ 1`). Induction: `(x − 1)ⁿ⁺¹ ≤ (xⁿ − 1)(x − 1) ≤ xⁿ⁺¹ − 1`, since `xⁿ + x ≥ 2`.

Source: https://math.stackexchange.com/questions/4086782
-/

namespace OMA.S_mse_4086782

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x → (x - 1) ^ n ≤ x ^ n - 1 := by
  sorry

end OMA.S_mse_4086782
