import Mathlib

/-!
# S_i < 1 for the partial sums of x_n = (1 - 3/(2n)) x_{n-1}

The question defines `x_1 = 1/2`, `x_n = (1 - 3/(2n)) x_{n-1}` and `S_i = x_1 + ... + x_i` and asks for a proof that `S_i < 1` for all `i`.
Formalized here: for a real sequence `x` with `x 1 = 1/2` and `x (n+1) = (1 - 3/(2(n+1))) * x n` for `n ≥ 1`, `∑ k ∈ Icc 1 i, x k < 1` for every `i ≥ 1`.

Source: https://math.stackexchange.com/questions/2344814
-/

namespace OMA.S_mse_2344814

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 / 2 → (∀ n : ℕ, 1 ≤ n → x (n + 1) = (1 - 3 / (2 * ((n : ℝ) + 1))) * x n) → ∀ i : ℕ, 1 ≤ i → ∑ k ∈ Finset.Icc 1 i, x k < 1 := by
  sorry

end OMA.S_mse_2344814
