import Mathlib

/-!
# A 2 × 2 matrix commuting with every 2 × 2 matrix is scalar

The question: let `A` be a `2 × 2` matrix with `AB = BA` for every `2 × 2` matrix `B`; prove that `A = aI` for some `a`. Real entries. Comparing entries of `AE₁₁ = E₁₁A` gives `a₁₂ = a₂₁ = 0`, and `AE₁₂ = E₁₂A` gives `a₁₁ = a₂₂`.

Source: https://math.stackexchange.com/questions/2856509
-/

namespace OMA.S_mse_2856509

theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ B : Matrix (Fin 2) (Fin 2) ℝ, A * B = B * A) → ∃ a : ℝ, A = !![a, 0; 0, a] := by
  sorry

end OMA.S_mse_2856509
