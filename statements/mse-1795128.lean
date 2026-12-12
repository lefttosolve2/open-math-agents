import Mathlib

/-!
# (a^p + b^p)^(p^2) ≡ a + b (mod p)

The question asks to show that for any integers `a, b` and prime `p`, `(a^p + b^p)^(p^2) ≡ a + b (mod p)`.

Source: https://math.stackexchange.com/questions/1795128
-/

namespace OMA.S_mse_1795128

theorem main : ∀ (p : ℕ) (a b : ℤ), p.Prime → (a ^ p + b ^ p) ^ (p ^ 2) ≡ a + b [ZMOD p] := by
  sorry

end OMA.S_mse_1795128
