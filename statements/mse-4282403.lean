import Mathlib

/-!
# aₙ = 4^{2n+1}/n^{2n} is non-increasing

The question asks to show that the sequence `aₙ = 4^{2n+1}/n^{2n}`, `n ≥ 1`, is descending.
Formalized here as `aₙ₊₁ ≤ aₙ` for all `n ≥ 1`. The strict form `aₙ₊₁ < aₙ` fails at `n = 1`, since `a₁ = a₂ = 64`; it holds for `n ≥ 2`.

Source: https://math.stackexchange.com/questions/4282403
-/

namespace OMA.S_mse_4282403

theorem main : ∀ n : ℕ, 1 ≤ n → (4 : ℝ) ^ (2 * (n + 1) + 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) ≤ (4 : ℝ) ^ (2 * n + 1) / (n : ℝ) ^ (2 * n) := by
  sorry

end OMA.S_mse_4282403
