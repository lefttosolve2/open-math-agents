import Mathlib

/-!
# A⁻¹ − (A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹A⁻¹

The question: for non-singular matrices `A` and `C`, prove `A⁻¹ − (A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹A⁻¹`. The identity uses `(A + C)⁻¹`, so `A + C` is taken non-singular as well. `A⁻¹ + C⁻¹ = A⁻¹(A + C)C⁻¹`, so `(A⁻¹ + C⁻¹)⁻¹ = C(A + C)⁻¹A`, and both sides equal `A⁻¹C(A + C)⁻¹`.

Source: https://math.stackexchange.com/questions/3820578
-/

namespace OMA.S_mse_3820578

theorem main : ∀ (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit C.det → IsUnit (A + C).det → A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ := by
  sorry

end OMA.S_mse_3820578
