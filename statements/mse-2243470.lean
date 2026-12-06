import Mathlib

/-!
# If A² = 0, then I + A is invertible with inverse I − A

The question: if `A² = O`, prove that `I + A` is invertible and find `(I + A)⁻¹`. Formalized for real `n × n` matrices. `(I + A)(I − A) = I − A² = I`, so `I + A` is a unit and `(I + A)⁻¹ = I − A`.

Source: https://math.stackexchange.com/questions/2243470
-/

namespace OMA.S_mse_2243470

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 2 = 0 → IsUnit (1 + A) ∧ (1 + A)⁻¹ = 1 - A := by
  sorry

end OMA.S_mse_2243470
