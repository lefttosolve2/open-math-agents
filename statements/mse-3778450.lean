import Mathlib

/-!
# If A times its transpose is invertible then A has at most as many rows as columns

The question asks to prove or disprove: for an `m × n` matrix `A`, if `A Aᵗ` is invertible then `m ≤ n`.
Formalized here as the true direction, for real matrices.

Source: https://math.stackexchange.com/questions/3778450
-/

namespace OMA.S_mse_3778450

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), IsUnit (A * A.transpose) → m ≤ n := by
  sorry

end OMA.S_mse_3778450
