import Mathlib

/-!
# 3 divides binom(3^n, k) for 0 < k < 3^n

The question asks how to prove that `C(3^n, k)` is divisible by `3` for all positive integers `k` smaller than `3^n`.
Formalized here: for natural numbers `n` and `k` with `0 < k < 3 ^ n`, `3 ∣ (3 ^ n).choose k`.

Source: https://math.stackexchange.com/questions/2804314
-/

namespace OMA.S_mse_2804314

theorem main : ∀ n k : ℕ, 0 < k → k < 3 ^ n → 3 ∣ Nat.choose (3 ^ n) k := by
  sorry

end OMA.S_mse_2804314
