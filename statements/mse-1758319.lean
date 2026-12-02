import Mathlib

/-!
# The sum of 2^k times binomial(n, k) is 3^n

The question asks how to show that `∑_{k=0}^n 2^k C(n, k) = 3^n`.
Formalized here: for every natural number `n`, the sum over `k` from `0` to `n` of `2 ^ k * n.choose k` equals `3 ^ n`.

Source: https://math.stackexchange.com/questions/1758319
-/

namespace OMA.S_mse_1758319

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k = 3 ^ n := by
  sorry

end OMA.S_mse_1758319
