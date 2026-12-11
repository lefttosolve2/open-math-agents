import Mathlib

/-!
# A ring containing ℂ has no ring homomorphism to ℝ

The question: let `R` be a ring with `ℂ` as a subring; show there is no ring homomorphism `R → ℝ`. The subring is given by a ring homomorphism `ι : ℂ → R` (injectivity is not needed). For `φ : R → ℝ`, `φ(ι(i))² = φ(ι(i²)) = −1`, impossible for a real number.

Source: https://math.stackexchange.com/questions/2429956
-/

namespace OMA.S_mse_2429956

theorem main : ∀ (R : Type) [Ring R] (ι : ℂ →+* R) (φ : R →+* ℝ), False := by
  sorry

end OMA.S_mse_2429956
