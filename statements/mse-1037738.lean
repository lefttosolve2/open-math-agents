import Mathlib

/-!
# An involutory matrix has eigenvalues ±1

The question: prove that an involutory matrix (`A² = I`) has eigenvalues `±1`. Stated for real `n × n` matrices: an eigenvalue `λ` with eigenvector `v ≠ 0` is `1` or `−1`. From `v = A²v = λ²v` and `v ≠ 0`, `λ² = 1`.

Source: https://math.stackexchange.com/questions/1037738
-/

namespace OMA.S_mse_1037738

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (v : Fin n → ℝ), A * A = 1 → v ≠ 0 → A.mulVec v = l • v → l = 1 ∨ l = -1 := by
  sorry

end OMA.S_mse_1037738
