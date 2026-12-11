import Mathlib

/-!
# x^2 ≡ x mod p^k implies x ≡ 0 or 1 mod p^k

The question asks to show that if `x` is an integer such that `x^2 ≡ x (mod p^k)`, then `x ≡ 0` or `x ≡ 1 (mod p^k)`, for `p` a prime and `k` a positive integer.

Source: https://math.stackexchange.com/questions/327742
-/

namespace OMA.S_mse_327742

theorem main : ∀ (p k : ℕ) (x : ℤ), p.Prime → 0 < k → x ^ 2 ≡ x [ZMOD (p : ℤ) ^ k] → x ≡ 0 [ZMOD (p : ℤ) ^ k] ∨ x ≡ 1 [ZMOD (p : ℤ) ^ k] := by
  sorry

end OMA.S_mse_327742
