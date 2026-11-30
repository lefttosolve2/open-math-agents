import Mathlib
-- Adapted from lefttosolve2/open-math-agents#124109 (Apache-2.0); modified.
open Matrix Polynomial

namespace OMA.S_mo_233344

/-- The desired trace is the first coefficient of a determinant divided
by its constant coefficient. Computing the determinant modulo X² suffices,
so the calculation can use one determinant over dual numbers without
forming the inverse matrix. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Mᵀ = M → (M + diagonal d).det ≠ 0 →
      (M * (M + diagonal d)⁻¹).trace =
        (det ((M + diagonal d).map C + (X : ℝ[X]) • M.map C)).coeff 1 /
          (M + diagonal d).det := by
  sorry

end OMA.S_mo_233344
