import Mathlib

/-!
# x_1 = 2, x_{n+1} = (x_n + 2/x_n)/2 implies x_n² ≥ 2

The question: `x₁ = 2` and `x_{n+1} = ½(x_n + 2/x_n)` for `n ≥ 1`; prove by induction that `x_n² ≥ 2` for every `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2116406
-/

namespace OMA.S_mse_2116406

theorem main : ∀ x : ℕ → ℝ, x 1 = 2 → (∀ n, 1 ≤ n → x (n + 1) = 1 / 2 * (x n + 2 / x n)) → ∀ n, 1 ≤ n → 2 ≤ x n ^ 2 := by
  sorry

end OMA.S_mse_2116406
