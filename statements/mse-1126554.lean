import Mathlib

/-!
# 2(p-3)! ≡ -1 (mod p) for a prime p > 3

The question asks to prove that if `p > 3` is a prime then `2(p-3)! ≡ -1 (mod p)`. The proof uses Wilson's theorem.

Source: https://math.stackexchange.com/questions/1126554
-/

namespace OMA.S_mse_1126554

theorem main : ∀ p : ℕ, p.Prime → 3 < p → 2 * ((p - 3).factorial : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
  sorry

end OMA.S_mse_1126554
