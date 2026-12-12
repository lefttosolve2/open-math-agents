import Mathlib

/-!
# √(n(n+1)) is not an integer for n ≥ 1

The question: prove that for all `n ∈ ℕ` (here `n ≥ 1`), `√(n(n+1))` is not an integer. If `m = √(n(n+1))` with `m` an integer, then `m ≥ 0` and `m² = n² + n`, strictly between `n²` and `(n+1)²`, so `n < m < n + 1`.

Source: https://math.stackexchange.com/questions/1466477
-/

namespace OMA.S_mse_1466477

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  sorry

end OMA.S_mse_1466477
