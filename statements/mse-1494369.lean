import Mathlib

/-!
# A = (a b; c d) satisfies A² − (a+d)A + (ad−bc)I = 0

The question: prove that every real matrix `A = (a b; c d)` satisfies `A² − (a + d)A + (ad − bc)I = O`. Entrywise computation.

Source: https://math.stackexchange.com/questions/1494369
-/

namespace OMA.S_mse_1494369

theorem main : ∀ a b c d : ℝ, !![a, b; c, d] ^ 2 - (a + d) • !![a, b; c, d] + (a * d - b * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  sorry

end OMA.S_mse_1494369
