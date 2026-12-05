import Mathlib

/-!
# The sum of C(n, k) for k ≥ 1 is 2^n - 1

The question asks how to prove that the sum of the binomial coefficients `C(n, k)` over `k = 1..n` is `2^n - 1`.
Formalized here with the index shifted to `k + 1` over `Finset.range n`.

Source: https://math.stackexchange.com/questions/1782383
-/

namespace OMA.S_mse_1782383

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, Nat.choose n (k + 1) = 2 ^ n - 1 := by
  sorry

end OMA.S_mse_1782383
