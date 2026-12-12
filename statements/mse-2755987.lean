import Mathlib

/-!
# The eigenvalues of the 4 × 4 matrix [[2,−1,−1,0],[−1,3,−1,−1],[−1,−1,3,−1],[0,−1,−1,2]] are exactly 0, 2, 4

The question: show that `0`, `2`, `4` are eigenvalues of `A = [[2,−1,−1,0],[−1,3,−1,−1],[−1,−1,3,−1],[0,−1,−1,2]]` and that they are the only ones. Stated over `ℝ`: `λ` has a nonzero eigenvector exactly when `λ ∈ {0, 2, 4}`. Eigenvectors: `(1,1,1,1)`, `(1,0,0,−1)`, `(0,1,−1,0)`. Conversely, from `Av = λv`, rows 2−3 give `(4−λ)(v₂−v₃) = 0`, rows 1−4 give `(2−λ)(v₁−v₄) = 0`, and the sum of all rows gives `λ(v₁+v₂+v₃+v₄) = 0`; for `λ ∉ {0,2,4}` these force `v = 0`.

Source: https://math.stackexchange.com/questions/2755987
-/

namespace OMA.S_mse_2755987

theorem main : ∀ l : ℝ, (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ Matrix.mulVec (!![2, -1, -1, 0; -1, 3, -1, -1; -1, -1, 3, -1; 0, -1, -1, 2] : Matrix (Fin 4) (Fin 4) ℝ) v = l • v) ↔ l = 0 ∨ l = 2 ∨ l = 4 := by
  sorry

end OMA.S_mse_2755987
