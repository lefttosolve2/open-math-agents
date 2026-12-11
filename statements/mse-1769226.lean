import Mathlib

/-!
# (2√3 + 4) sin x + 4 cos x lies between −2(2 + √5) and 2(2 + √5)

The question: prove that `(2√3 + 4) sin x + 4 cos x` lies between `−2(2 + √5)` and `2(2 + √5)`. By Cauchy–Schwarz the square of the expression is at most `(2√3 + 4)² + 16 = 44 + 16√3`, and `44 + 16√3 ≤ 36 + 16√5 = (2(2 + √5))²` because `1 + 2√3 ≤ 2√5` (square: `13 + 4√3 ≤ 20`, i.e. `48 ≤ 49`).

Source: https://math.stackexchange.com/questions/1769226
-/

namespace OMA.S_mse_1769226

theorem main : ∀ x : ℝ, -(2 * (2 + Real.sqrt 5)) ≤ (2 * Real.sqrt 3 + 4) * Real.sin x + 4 * Real.cos x ∧ (2 * Real.sqrt 3 + 4) * Real.sin x + 4 * Real.cos x ≤ 2 * (2 + Real.sqrt 5) := by
  sorry

end OMA.S_mse_1769226
