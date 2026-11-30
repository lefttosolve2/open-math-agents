import Mathlib

/-! Source: https://mathoverflow.net/questions/204685 -/

namespace OMA.S_mo_204685

open scoped TensorProduct

/-- Matrices for the adjoint coefficients of the trivial two-dimensional representation. -/
abbrev Coeff := Matrix (Fin 2) (Fin 2) ℚ

/-- The cup square with tensor-product coefficients need not have twice its class equal to zero. -/
theorem main : ∃ u : (ℤ × ℤ) →+ Coeff,
    ∀ c : ℤ, c ≠ 0 →
      ¬ ∃ f : (ℤ × ℤ) → (Coeff ⊗[ℤ] Coeff),
        ∀ g h, c • (u g ⊗ₜ[ℤ] u h) = f h - f (g + h) + f g := by sorry

end OMA.S_mo_204685
