import Mathlib

/-!
# For an odd prime p, a^{2p−1} ≡ a (mod 2p)

The question asks: if `p` is an odd prime, prove that `a^{2p−1} ≡ a (mod 2p)`.
Formalized here for every integer `a` and every prime `p ≠ 2`.

Source: https://math.stackexchange.com/questions/1146366
-/

namespace OMA.S_mse_1146366

theorem main : ∀ (p : ℕ) (a : ℤ), p.Prime → p ≠ 2 → a ^ (2 * p - 1) ≡ a [ZMOD 2 * p] := by
  sorry

end OMA.S_mse_1146366
