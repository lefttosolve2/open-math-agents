import Mathlib

/-!
# The multiplicative order modulo p divides p - 1

The question asks to show that the multiplicative order mod `p` exists and divides `p - 1`.
Formalized here: for a prime `p` and nonzero `a` in `ZMod p`, `orderOf a ∣ p - 1`.

Source: https://math.stackexchange.com/questions/1497484
-/

namespace OMA.S_mse_1497484

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ≠ 0 → orderOf a ∣ p - 1 := by
  sorry

end OMA.S_mse_1497484
