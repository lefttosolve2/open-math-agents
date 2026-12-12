import Mathlib

/-!
# A 2×2 real matrix with A^2011 = 0 has A^2 = 0

The question asks: if `A ∈ Mat(2, ℝ)` satisfies `A^2011 = 0`, prove `A^2 = 0`.
Formalized here for `A : Matrix (Fin 2) (Fin 2) ℝ`.

Source: https://math.stackexchange.com/questions/577944
-/

namespace OMA.S_mse_577944

theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A ^ 2011 = 0 → A ^ 2 = 0 := by
  sorry

end OMA.S_mse_577944
