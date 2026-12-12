import Mathlib

/-!
# If A is antisymmetric, then tr(A²) ≤ 0

The question: let `A` be a real `n × n` matrix with `Aᵀ = −A`; prove that `tr(A²) ≤ 0`. `tr(A²) = Σᵢ Σⱼ AᵢⱼAⱼᵢ = −Σᵢ Σⱼ Aᵢⱼ² ≤ 0`.

Source: https://math.stackexchange.com/questions/1094967
-/

namespace OMA.S_mse_1094967

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → (A * A).trace ≤ 0 := by
  sorry

end OMA.S_mse_1094967
