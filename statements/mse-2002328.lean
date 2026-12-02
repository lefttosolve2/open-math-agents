import Mathlib

/-!
# A ring of characteristic 0 contains a copy of the integers

The question asks for a proof that a ring `R` with `1` and characteristic `0` contains a subring in
one-to-one correspondence with `ℤ`.
Formalized here: there is an injective ring homomorphism `ℤ → R`.

Source: https://math.stackexchange.com/questions/2002328
-/

namespace OMA.S_mse_2002328

theorem main : ∀ (R : Type) [Ring R] [CharZero R], ∃ f : ℤ →+* R, Function.Injective f := by
  sorry

end OMA.S_mse_2002328
