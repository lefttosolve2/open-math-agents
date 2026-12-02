import Mathlib

/-!
# T² + 2T + Id = 0 makes T invertible

The question asks for a proof that a linear endomorphism `T` with `T² + 2T + Id = 0` is invertible.
Formalized here: for a linear endomorphism `T` of a vector space over a field, if
`T ^ 2 + 2 • T + 1 = 0` then `T` is a unit of the endomorphism ring.

Source: https://math.stackexchange.com/questions/3267841
-/

namespace OMA.S_mse_3267841

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V),
    T ^ 2 + 2 • T + 1 = 0 → IsUnit T := by
  sorry

end OMA.S_mse_3267841
