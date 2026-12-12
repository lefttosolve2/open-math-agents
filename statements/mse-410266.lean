import Mathlib

/-!
# The preimage of a maximal ideal need not be maximal: the zero ideal of ℚ pulls back to the zero ideal of ℤ

The question: a textbook says that for a ring homomorphism `f : R → S` of commutative rings, the preimage of a maximal ideal of `S` need not be maximal in `R`, with the inclusion `ℤ → ℚ` as the counterexample; the asker's "proof" that it is always maximal must fail somewhere. Stated: the claim fails for the inclusion `ℤ → ℚ`. The zero ideal of the field `ℚ` is maximal, its preimage is the zero ideal of `ℤ`, and that is not maximal because `ℤ` is not a field. (The asker's argument breaks because `ℤ/ker h` embeds in `S/P` without being onto it, and a subring of a field need not be a field.)

Source: https://math.stackexchange.com/questions/410266
-/

namespace OMA.S_mse_410266

theorem main : ¬ ∀ P : Ideal ℚ, P.IsMaximal → (P.comap (Int.castRingHom ℚ)).IsMaximal := by
  sorry

end OMA.S_mse_410266
