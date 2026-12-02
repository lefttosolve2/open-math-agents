import Mathlib

/-!
# 1 + C(n,1)·2 + C(n,2)·4 + ... + C(n,n)·2^n = 3^n

The question asks for a combinatorial proof of `1 + C(n,1)·2 + C(n,2)·2^2 + ... + C(n,n)·2^n = 3^n`.
Formalized here: for every natural number `n`, the sum over `k` from `0` to `n` of `C(n,k) * 2^k` equals `3^n`.

Source: https://math.stackexchange.com/questions/509487
-/

namespace OMA.S_mse_509487

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k = 3 ^ n := by
  sorry

end OMA.S_mse_509487
