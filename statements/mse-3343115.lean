import Mathlib

/-!
# (P⁻¹AP)ⁿ = P⁻¹AⁿP

The question: `P` and `A` are square matrices and `P` is invertible; prove `(P⁻¹AP)ⁿ = P⁻¹AⁿP`. Real `m × m` matrices, `n ≥ 0`. Induction on `n`: `(P⁻¹AP)ⁿ⁺¹ = P⁻¹AⁿP · P⁻¹AP = P⁻¹Aⁿ(PP⁻¹)AP = P⁻¹Aⁿ⁺¹P`.

Source: https://math.stackexchange.com/questions/3343115
-/

namespace OMA.S_mse_3343115

theorem main : ∀ (m : ℕ) (P A : Matrix (Fin m) (Fin m) ℝ), IsUnit P → ∀ n : ℕ, (P⁻¹ * A * P) ^ n = P⁻¹ * A ^ n * P := by
  sorry

end OMA.S_mse_3343115
