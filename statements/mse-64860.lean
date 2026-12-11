import Mathlib

/-!
# (1 + 1/(n+1))^(n+1) > (1 + 1/n)^n

The question: prove that `(1 + 1/(n+1))^(n+1) > (1 + 1/n)^n` for `n ∈ ℕ`. Stated for `n ≥ 1` (so that `1/n` is defined).

Source: https://math.stackexchange.com/questions/64860
-/

namespace OMA.S_mse_64860

theorem main : ∀ n : ℕ, 1 ≤ n → (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) > (1 + 1 / (n : ℝ)) ^ n := by
  sorry

end OMA.S_mse_64860
