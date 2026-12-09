import Mathlib

/-!
# I + M commutes with the inverse of I - M

The question asks to show that `I_n + M` and `(I_n - M)^{-1}` commute for an `n × n` matrix `M`.
Formalized here for real matrices, with `⁻¹` the matrix inverse (which Lean sets to `0` when `I - M` is singular, where the identity holds trivially).

Source: https://math.stackexchange.com/questions/2245329
-/

namespace OMA.S_mse_2245329

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), (1 + M) * (1 - M)⁻¹ = (1 - M)⁻¹ * (1 + M) := by
  sorry

end OMA.S_mse_2245329
