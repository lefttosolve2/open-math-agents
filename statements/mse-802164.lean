import Mathlib

/-!
# 2 + 8 + 24 + ... + n 2^n = 2(1 + (n-1) 2^n)

The question asks for an induction proof of `∑_{k=1}^n k 2^k = 2(1 + (n-1) 2^n)`.
Formalized here: that identity in the integers, with the sum indexed from `0` to `n - 1`.

Source: https://math.stackexchange.com/questions/802164
-/

namespace OMA.S_mse_802164

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℤ) + 1) * 2 ^ (k + 1) = 2 * (1 + ((n : ℤ) - 1) * 2 ^ n) := by
  sorry

end OMA.S_mse_802164
