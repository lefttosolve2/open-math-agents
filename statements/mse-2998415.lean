import Mathlib

/-!
# x_(n+1) = (2 + x_n^2)/(2x_n) with x_1 = 4 is decreasing

The question asks to show that the sequence with `x_1 = 4` and `x_{n+1} = (2 + x_n^2)/(2x_n)` for `n ∈ ℕ` is decreasing.
Formalized here for any real sequence `x` with those two properties, indexed from `n = 1`.

Source: https://math.stackexchange.com/questions/2998415
-/

namespace OMA.S_mse_2998415

theorem main : ∀ x : ℕ → ℝ, x 1 = 4 → (∀ n, 1 ≤ n → x (n + 1) = (2 + x n ^ 2) / (2 * x n)) → ∀ n, 1 ≤ n → x (n + 1) < x n := by
  sorry

end OMA.S_mse_2998415
