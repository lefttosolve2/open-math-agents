import Mathlib

/-!
# Hom(Z_n, Z) = 0 for n >= 2

The question asks for a proof that `Hom(ℤ_n, ℤ) = 0` for `n ≥ 2`.
Formalized here: every additive homomorphism `ZMod n → ℤ` is zero.

Source: https://math.stackexchange.com/questions/604595
-/

namespace OMA.S_mse_604595

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ f : ZMod n →+ ℤ, f = 0 := by
  sorry

end OMA.S_mse_604595
