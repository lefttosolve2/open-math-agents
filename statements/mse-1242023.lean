import Mathlib

/-!
# ∑_{i=2}^{n} 1/((i − 1)i) = (n − 1)/n

The question: prove by induction that `∑_{i=2}^{n} 1/((i − 1)i) = (n − 1)/n`. Stated over `ℚ` for `n ≥ 1` (for `n = 1` the sum is empty and both sides are `0`). The step is `(m − 1)/m + 1/(m(m + 1)) = m/(m + 1)`.

Source: https://math.stackexchange.com/questions/1242023
-/

namespace OMA.S_mse_1242023

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ i ∈ Finset.Icc 2 n, (1 : ℚ) / (((i : ℚ) - 1) * i) = ((n : ℚ) - 1) / n := by
  sorry

end OMA.S_mse_1242023
