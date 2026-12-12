import Mathlib

/-!
# A³ = 0 makes I − A invertible with inverse I + A + A²

The question: if `A` is an `n × n` matrix with `A^3 = 0`, show that `I − A` is invertible with inverse `I + A + A^2`. Formalized for real matrices. Both products `(I − A)(I + A + A²)` and `(I + A + A²)(I − A)` equal `I − A³ = I`.

Source: https://math.stackexchange.com/questions/406240
-/

namespace OMA.S_mse_406240

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 3 = 0 → IsUnit (1 - A) ∧ (1 - A)⁻¹ = 1 + A + A ^ 2 := by
  sorry

end OMA.S_mse_406240
