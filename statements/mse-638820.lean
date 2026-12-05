import Mathlib

/-!
# (a^b)^c = a^(bc)

The question asks for a proof of `(a^b)^c = a^(bc)`.
Formalized here: for an integer base `a` and natural exponents `b, c`.

Source: https://math.stackexchange.com/questions/638820
-/

namespace OMA.S_mse_638820

theorem main : ∀ (a : ℤ) (b c : ℕ), (a ^ b) ^ c = a ^ (b * c) := by
  sorry

end OMA.S_mse_638820
