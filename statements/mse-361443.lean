import Mathlib

/-!
# Exactly one ring homomorphism from Z to a ring R

The question asks for a proof that for a ring `R` there is exactly one ring homomorphism `ℤ → R`.
Formalized here: for every ring `R` there is a ring homomorphism `φ : ℤ →+* R` such that every ring homomorphism `ψ : ℤ →+* R` equals `φ`.

Source: https://math.stackexchange.com/questions/361443
-/

namespace OMA.S_mse_361443

theorem main : ∀ (R : Type) [Ring R], ∃ φ : ℤ →+* R, ∀ ψ : ℤ →+* R, ψ = φ := by
  sorry

end OMA.S_mse_361443
