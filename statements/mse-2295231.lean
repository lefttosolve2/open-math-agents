import Mathlib

/-!
# a₁₁² + a₂₂² + a₁₂² + a₂₁² ≤ 1/10 implies I + A is invertible

The question: let `A = (aᵢⱼ)` be a real `2 × 2` matrix with `a₁₁² + a₂₂² + a₁₂² + a₂₁² ≤ 1/10` (the title says `≤`, the body `<`; the `≤` form is the stronger one and is the one stated). Prove `I + A` is invertible. With `a, b, c, d` the entries, `det(I + A) = (1 + a)(1 + d) − bc ≥ (1 + a + d)²/2 + 1/2 − (a² + b² + c² + d²)/2 > 0`.

Source: https://math.stackexchange.com/questions/2295231
-/

namespace OMA.S_mse_2295231

theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A 0 0 ^ 2 + A 1 1 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 ≤ 1 / 10 → IsUnit (1 + A) := by
  sorry

end OMA.S_mse_2295231
