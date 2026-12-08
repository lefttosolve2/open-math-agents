import Mathlib

/-!
# The 2 × 2 real matrices commuting with [[2, 3], [1, 4]] are exactly [[m, 3n], [n, m + 2n]]

The question: find all `2 × 2` matrices that commute with `[[2, 3], [1, 4]]`; the given answer is `[[m, 3n], [n, m + 2n]]`. Stated over `ℝ`: `X` commutes with the matrix if and only if `X = [[m, 3n], [n, m + 2n]]` for some reals `m, n`. Comparing entries of the two products gives `X₀₁ = 3X₁₀` and `X₁₁ = X₀₀ + 2X₁₀`.

Source: https://math.stackexchange.com/questions/933690
-/

namespace OMA.S_mse_933690

theorem main : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, !![2, 3; 1, 4] * X = X * !![2, 3; 1, 4] ↔ ∃ m n : ℝ, X = !![m, 3 * n; n, m + 2 * n] := by
  sorry

end OMA.S_mse_933690
