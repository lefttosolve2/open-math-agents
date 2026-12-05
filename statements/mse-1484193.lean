import Mathlib

/-!
# Sum of the first n terms of 4 + 44 + 444 + ...

The question asks for the sum of the first `n` terms of `4 + 44 + 444 + ⋯`.
Formalized here with the `k`-th term written as `4·(1 + 10 + ⋯ + 10^k)`: the sum is `4(10^{n+1} - 9n - 10)/81`.

Source: https://math.stackexchange.com/questions/1484193
-/

namespace OMA.S_mse_1484193

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), (4 : ℚ) * 10 ^ j) = 4 * (10 ^ (n + 1) - 9 * n - 10) / 81 := by
  sorry

end OMA.S_mse_1484193
