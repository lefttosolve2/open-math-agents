import Mathlib

/-!
# a^((p-1)/2) ≡ ±1 mod p

The question asks to show that for an odd prime `p` with `p ∤ a`, `a^((p-1)/2) ≡ ±1 (mod p)`.
Formalized here: for a prime `p ≠ 2` and a nonzero `a` in `ZMod p`, `a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1`.

Source: https://math.stackexchange.com/questions/1674754
-/

namespace OMA.S_mse_1674754

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ a : ZMod p, a ≠ 0 → a ^ ((p - 1) / 2) = 1 ∨ a ^ ((p - 1) / 2) = -1 := by
  sorry

end OMA.S_mse_1674754
