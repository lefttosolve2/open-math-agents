import Mathlib

/-!
# For an idempotent e, eR ∩ (1 − e)R = {0}, with identities e and 1 − e

The question: for a ring `R` and an idempotent `e ∈ R`, show that `eR ∩ (1 − e)R = {0}`, and that `eR` and `(1 − e)R` are subrings with multiplicative identity. Commutative `R` here, so `eR` is the ideal `(e)`; the identities are `e` and `1 − e`. If `x ∈ eR ∩ (1 − e)R`, then `x = e(1 − e)x = 0`.

Source: https://math.stackexchange.com/questions/2981380
-/

namespace OMA.S_mse_2981380

theorem main : ∀ (R : Type) [CommRing R] (e : R), e * e = e → Ideal.span {e} ⊓ Ideal.span {1 - e} = ⊥ ∧ (∀ x ∈ Ideal.span {e}, e * x = x) ∧ (∀ x ∈ Ideal.span {1 - e}, (1 - e) * x = x) := by
  sorry

end OMA.S_mse_2981380
