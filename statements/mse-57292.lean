import Mathlib

/-!
# Not every complex 2 × 2 matrix is a square: [[0, 1], [0, 0]] has no square root

The question: true or false, every `A ∈ M₂(ℂ)` is `X²` for some `X ∈ M₂(ℂ)`? False. If `X² = [[0, 1], [0, 0]]` with `X = [[a, b], [c, d]]`, then `b(a + d) = 1` and `c(a + d) = 0`, so `c = 0`, then `a² = d² = 0`, so `a + d = 0`, a contradiction.

Source: https://math.stackexchange.com/questions/57292
-/

namespace OMA.S_mse_57292

theorem main : ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℂ, ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X ^ 2 = A := by
  sorry

end OMA.S_mse_57292
