import Mathlib

/-!
# nx(1 − x)ⁿ is bounded by 1 on [0, 1], uniformly in n ≥ 1

The question: show that `fₙ(x) = nx(1 − x)ⁿ` is uniformly bounded on `[0, 1]` for `n ≥ 1`. Bernoulli gives `1 + nx ≤ (1 + x)ⁿ`, so `(1 − x)ⁿ(1 + nx) ≤ (1 − x²)ⁿ ≤ 1`, and `0 ≤ nx(1 − x)ⁿ ≤ 1`.

Source: https://math.stackexchange.com/questions/3720615
-/

namespace OMA.S_mse_3720615

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |(n : ℝ) * x * (1 - x) ^ n| ≤ 1 := by
  sorry

end OMA.S_mse_3720615
