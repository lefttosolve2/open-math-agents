import Mathlib

/-!
# 1^2 + 3^2 + ... + (2n-1)^2 = (4n^3 - n)/3

The question asks to prove `1^2 + 3^2 + ... + (2n-1)^2 = (4n^3 - n)/3`.
Formalized here for every natural `n`, over the rationals; the k-th odd number is `2k + 1` for `k < n`.

Source: https://math.stackexchange.com/questions/623504
-/

namespace OMA.S_mse_623504

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * (k : ℚ) + 1) ^ 2 = (4 * (n : ℚ) ^ 3 - n) / 3 := by
  sorry

end OMA.S_mse_623504
