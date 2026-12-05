import Mathlib

/-!
# The geometric series with a = 2, r = 2

The question asks for the sum of a geometric series with first term `2` and ratio `2`.
Formalized here: for every `n`, `∑_{i<n} 2 · 2^i + 2 = 2^(n+1)`.

Source: https://math.stackexchange.com/questions/994533
-/

namespace OMA.S_mse_994533

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 * 2 ^ i + 2 = 2 ^ (n + 1) := by
  sorry

end OMA.S_mse_994533
