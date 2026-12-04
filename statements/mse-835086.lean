import Mathlib

/-!
# The kernel of a ring map ℤ → ℚ is not a maximal ideal

The question asks: for a ring homomorphism `f : ℤ → ℚ`, show that `f^{-1}(⟨0⟩)` is not a maximal ideal of `ℤ`.

Source: https://math.stackexchange.com/questions/835086
-/

namespace OMA.S_mse_835086

theorem main : ∀ f : ℤ →+* ℚ, ¬ (Ideal.comap f ⊥).IsMaximal := by
  sorry

end OMA.S_mse_835086
