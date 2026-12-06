import Mathlib

/-!
# For normal A, B = 2AAᵀ(Aᵀ − A) need not be symmetric

The question: let `A` be an `n × n` matrix with `AAᵀ = AᵀA` and `B = 2AAᵀ(Aᵀ − A)`; prove or disprove `Bᵀ = B`. Disproved here with real `2 × 2` matrices: `A = [[0, 1], [−1, 0]]` is normal (`AAᵀ = I`), and `B = 2(Aᵀ − A)` has `B₀₁ = −4` but `B₁₀ = 4`. (In general `Bᵀ = −B`.)

Source: https://math.stackexchange.com/questions/1076048
-/

namespace OMA.S_mse_1076048

theorem main : ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A * A.transpose = A.transpose * A → ((2 : ℝ) • (A * A.transpose * (A.transpose - A))).transpose = (2 : ℝ) • (A * A.transpose * (A.transpose - A)) := by
  sorry

end OMA.S_mse_1076048
