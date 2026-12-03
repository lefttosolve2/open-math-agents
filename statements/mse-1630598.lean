import Mathlib

/-!
# 3 + 9 + 15 + ... + (6n - 3) = 3n^2

The question asks for an induction proof of `3 + 9 + 15 + ... + (6n - 3) = 3n^2`.
Formalized here: for every `n`, `∑_{i<n} (6i + 3) = 3 n^2`.

Source: https://math.stackexchange.com/questions/1630598
-/

namespace OMA.S_mse_1630598

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (6 * i + 3) = 3 * n ^ 2 := by
  sorry

end OMA.S_mse_1630598
