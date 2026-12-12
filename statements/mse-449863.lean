import Mathlib

/-!
# If AX = B has a unique solution for one B, it has a unique solution for every B

The question: `A` is a square matrix; show that if `AX = B` has a unique solution for one column `B`, it has a unique solution for every `B`. Stated for real `n × n` matrices. If `Ax = Ay` then `A(x − y + x₀) = B₀`, so `x − y + x₀ = x₀` and `x = y`; an injective linear map of `ℝⁿ` to itself is onto.

Source: https://math.stackexchange.com/questions/449863
-/

namespace OMA.S_mse_449863

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Fin n → ℝ), (∃! x : Fin n → ℝ, A.mulVec x = B₀) → ∀ B : Fin n → ℝ, ∃! x : Fin n → ℝ, A.mulVec x = B := by
  sorry

end OMA.S_mse_449863
