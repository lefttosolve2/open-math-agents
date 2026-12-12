import Mathlib

/-!
# 1 + 5 + 9 + ... + (4n-3) = 2n^2 - n

The question asks for a proof of `1 + 5 + 9 + ... + (4n-3) = 2n^2 - n` without induction.
Formalized here: for every `n`, `∑_{i<n} (4i + 1) + n = 2 n^2`.

Source: https://math.stackexchange.com/questions/1802846
-/

namespace OMA.S_mse_1802846

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (4 * i + 1) + n = 2 * n ^ 2 := by
  sorry

end OMA.S_mse_1802846
