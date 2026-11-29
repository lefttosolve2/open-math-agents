import Mathlib

open scoped ComplexOrder Matrix

namespace OMA.S_mo_385098

/-- The epigraph of the largest eigenvalue of `D Dᴴ`, where
`D = A + B X C`, is the block positive-semidefinite constraint from
the Schur complement. Intersect it with the original strict entrywise
unit-disk constraint on `X`. Even for scalar matrices the infimum over
this open constraint need not be attained. -/
theorem main :
    (∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℂ)
      (B : Matrix (Fin m) (Fin k) ℂ) (C : Matrix (Fin k) (Fin n) ℂ)
      (X : Matrix (Fin k) (Fin k) ℂ) (d : ℝ),
      let D := A + B * X * C
      ((∀ i j, ‖X i j‖ < 1) ∧
        ∀ i, (Matrix.isHermitian_mul_conjTranspose_self D).eigenvalues i ≤ d) ↔
      ((∀ i j, ‖X i j‖ < 1) ∧
        (Matrix.fromBlocks ((d : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
          D Dᴴ (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef)) ∧
    ¬ ∃ x : ℂ, ‖x‖ < 1 ∧ ∀ y : ℂ, ‖y‖ < 1 → ‖1 + x‖ ^ 2 ≤ ‖1 + y‖ ^ 2 := by
  sorry

end OMA.S_mo_385098
