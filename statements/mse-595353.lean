import Mathlib

/-!
# For symmetric S, (SA)ᵀB = (SB)ᵀA

The question takes a symmetric `n × n` matrix `S` and vectors `A`, `B`, and asks to prove `(SA)ᵀ B = (SB)ᵀ A`.
Formalized here over the reals with `dotProduct` for `xᵀ y`.

Source: https://math.stackexchange.com/questions/595353
-/

namespace OMA.S_mse_595353

theorem main : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ), S.transpose = S → dotProduct (Matrix.mulVec S a) b = dotProduct (Matrix.mulVec S b) a := by
  sorry

end OMA.S_mse_595353
