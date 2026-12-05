import Mathlib

/-!
# No real 2×2 matrix A has A^2004 = diag(−1, −2)

The question: show that there is no `A ∈ M₂(ℝ)` such that `A^2004 = [[−1, 0], [0, −2]]`. The proof sets `B = A^1002`, so `B² = D`; `B` commutes with `D`, whose diagonal entries differ, so `B` is diagonal and `B₀₀² = −1`.

Source: https://math.stackexchange.com/questions/58460
-/

namespace OMA.S_mse_58460

theorem main : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A ^ 2004 = !![-1, 0; 0, -2] := by
  sorry

end OMA.S_mse_58460
