import Mathlib

/-!
# 2(p-3)! ≡ -1 mod p for an odd prime p

The question asks to prove that for an odd prime `p`, `2 (p-3)! ≡ -1 (mod p)`.
Formalized here: for a prime `p ≠ 2`, `(2 * (p - 3)! : ZMod p) = -1`.

Source: https://math.stackexchange.com/questions/2185067
-/

namespace OMA.S_mse_2185067

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ((2 * (p - 3).factorial : ℕ) : ZMod p) = -1 := by
  sorry

end OMA.S_mse_2185067
