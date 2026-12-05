import Mathlib

/-!
# If a^p ≡ b^p (mod p) for a prime p then a^p ≡ b^p (mod p²)

The question asks: for a prime `p` with `p ∤ a` and `p ∤ b`, if `a^p ≡ b^p (mod p)` then `a^p ≡ b^p (mod p²)`.
Formalized here for integers `a`, `b`; the hypotheses `p ∤ a`, `p ∤ b` are not needed and are dropped.

Source: https://math.stackexchange.com/questions/1899525
-/

namespace OMA.S_mse_1899525

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → a ^ p ≡ b ^ p [ZMOD (p : ℤ)] → a ^ p ≡ b ^ p [ZMOD (p : ℤ) ^ 2] := by
  sorry

end OMA.S_mse_1899525
