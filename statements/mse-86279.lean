import Mathlib

/-!
# A surjective ring homomorphism from a field to a nontrivial ring is a bijection

The question asks for a proof that a surjective ring homomorphism `φ : F → R` from a field `F` is a bijection.
Formalized here: for a nontrivial ring `R`.

Source: https://math.stackexchange.com/questions/86279
-/

namespace OMA.S_mse_86279

theorem main : ∀ (F R : Type) [Field F] [Ring R] [Nontrivial R] (φ : F →+* R), Function.Surjective φ → Function.Bijective φ := by
  sorry

end OMA.S_mse_86279
