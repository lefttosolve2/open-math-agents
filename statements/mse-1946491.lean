import Mathlib

/-!
# (1,1,1,0), (1,1,0,1), (1,0,1,1), (0,1,1,1) are linearly independent

The question: prove that the vectors `(1,1,1,0)`, `(1,1,0,1)`, `(1,0,1,1)`, `(0,1,1,1)` of `ℝ⁴` are linearly independent. If `∑ gᵢ vᵢ = 0`, the four coordinates give `g₀+g₁+g₂ = 0`, `g₀+g₁+g₃ = 0`, `g₀+g₂+g₃ = 0`, `g₁+g₂+g₃ = 0`; adding them gives `∑ gᵢ = 0`, so each `gᵢ = 0`.

Source: https://math.stackexchange.com/questions/1946491
-/

namespace OMA.S_mse_1946491

theorem main : LinearIndependent ℝ (![![1, 1, 1, 0], ![1, 1, 0, 1], ![1, 0, 1, 1], ![0, 1, 1, 1]] : Fin 4 → Fin 4 → ℝ) := by
  sorry

end OMA.S_mse_1946491
