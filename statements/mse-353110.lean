import Mathlib

/-!
# A²⁷ = A⁶⁴ = I implies A = I

The question: let `A^27 = A^64 = I`; show `A = I`. Formalized for real `n × n` matrices. Since `27 · 19 = 64 · 8 + 1`, `A = A · (A^64)^8 = A^513 = (A^27)^19 = I`.

Source: https://math.stackexchange.com/questions/353110
-/

namespace OMA.S_mse_353110

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A ^ 27 = 1 → A ^ 64 = 1 → A = 1 := by
  sorry

end OMA.S_mse_353110
