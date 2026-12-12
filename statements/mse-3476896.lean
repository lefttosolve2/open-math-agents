import Mathlib

/-!
# 1 + 4 + 7 + ... + (3n-2) = n(3n-1)/2

The question asks for a strong induction proof of `1 + 4 + 7 + ... + (3x-2) = x(3x-1)/2`.
Formalized here: for every `n`, `2 * ∑_{i<n} (3i+1) + n = 3 n^2`.

Source: https://math.stackexchange.com/questions/3476896
-/

namespace OMA.S_mse_3476896

theorem main : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (3 * i + 1) + n = 3 * n ^ 2 := by
  sorry

end OMA.S_mse_3476896
