import Mathlib

/-!
# n! ≤ ((n + 1)/2)ⁿ

The question: show `n! ≤ ((n + 1)/2)ⁿ` by induction. Stated for every natural `n` over the reals. The step needs `((n + 2)/2)ⁿ⁺¹ ≥ 2((n + 1)/2)ⁿ⁺¹`, i.e. `(1 + 1/(n + 1))ⁿ⁺¹ ≥ 2`, which is Bernoulli's inequality.

Source: https://math.stackexchange.com/questions/76130
-/

namespace OMA.S_mse_76130

theorem main : ∀ n : ℕ, (Nat.factorial n : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ n := by
  sorry

end OMA.S_mse_76130
