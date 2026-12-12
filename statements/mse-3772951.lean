import Mathlib

/-!
# If A is invertible and (A − B)C = BA⁻¹, then C(A − B) = A⁻¹B

The question: for square matrices `A, B, C` of one size with `A` invertible, prove that `(A − B)C = BA⁻¹` implies `C(A − B) = A⁻¹B`. Stated for real `n × n` matrices, with invertibility as `IsUnit A.det`. Multiplying on the right by `A` gives `(A − B)(I + CA) = A`, so `A⁻¹(A − B)` has right inverse `I + CA`; for square matrices it is also a left inverse, and expanding `(I + CA)A⁻¹(A − B) = I` gives the claim.

Source: https://math.stackexchange.com/questions/3772951
-/

namespace OMA.S_mse_3772951

theorem main : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → (A - B) * C = B * A⁻¹ → C * (A - B) = A⁻¹ * B := by
  sorry

end OMA.S_mse_3772951
