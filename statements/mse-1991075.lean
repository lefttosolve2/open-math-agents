import Mathlib

/-!
# If p ≡ 7 (mod 8) is prime then 2^{(p−1)/2} ≡ 1 (mod p)

The question asks: suppose `p` is a prime with `p ≡ 7 (mod 8)`; if `t = (p − 1)/2`, prove that `2^t ≡ 1 (mod p)`.

Source: https://math.stackexchange.com/questions/1991075
-/

namespace OMA.S_mse_1991075

theorem main : ∀ p : ℕ, p.Prime → p % 8 = 7 → 2 ^ ((p - 1) / 2) ≡ 1 [MOD p] := by
  sorry

end OMA.S_mse_1991075
