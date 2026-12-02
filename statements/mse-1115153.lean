import Mathlib

/-!
# R/I is a field for a nonzero prime ideal I of a PID R

The question asks to show that `R/I` is a field when `R` is a principal ideal domain and `I` is a nonzero prime ideal (the quotient has no zero divisors).
Formalized here: for a commutative ring `R` that is a domain and a principal ideal ring, and an ideal `I ≠ ⊥` that is prime, `IsField (R ⧸ I)`.

Source: https://math.stackexchange.com/questions/1115153
-/

namespace OMA.S_mse_1115153

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (I : Ideal R), I ≠ ⊥ → I.IsPrime → IsField (R ⧸ I) := by
  sorry

end OMA.S_mse_1115153
