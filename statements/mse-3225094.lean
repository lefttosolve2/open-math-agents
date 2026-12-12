import Mathlib

/-!
# If u₁ = 1 and uₙ₊₁ = n + Σₖ₌₁ⁿ uₖ², then uₙ is never a square for n ≥ 2

The question: with `u₁ = 1` and `uₙ₊₁ = n + Σ_{k=1}^{n} uₖ²`, show that `uₙ` is not a perfect square for `n ≥ 2`. Stated for `u : ℕ → ℕ` (the value `u 0` plays no part). Subtracting consecutive relations gives `uₙ₊₁ = uₙ² + uₙ + 1` for `n ≥ 2`, which lies strictly between `uₙ²` and `(uₙ + 1)²`; and `u₂ = 2`.

Source: https://math.stackexchange.com/questions/3225094
-/

namespace OMA.S_mse_3225094

theorem main : ∀ u : ℕ → ℕ, u 1 = 1 → (∀ n : ℕ, 1 ≤ n → u (n + 1) = n + ∑ k ∈ Finset.Icc 1 n, u k ^ 2) → ∀ n : ℕ, 2 ≤ n → ¬ IsSquare (u n) := by
  sorry

end OMA.S_mse_3225094
