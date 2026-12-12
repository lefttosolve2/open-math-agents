import Mathlib

/-!
# 4^((p-1)/2) ≡ 1 (mod p) for a prime p ≡ 3 (mod 4)

The question asks to prove that if `p` is a prime of the form `4k + 3`, then `4^((p−1)/2) ≡ 1 (mod p)`.

Source: https://math.stackexchange.com/questions/1028357
-/

namespace OMA.S_mse_1028357

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 → 4 ^ ((p - 1) / 2) % p = 1 := by
  sorry

end OMA.S_mse_1028357
