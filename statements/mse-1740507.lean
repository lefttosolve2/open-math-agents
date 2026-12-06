import Mathlib

/-!
# If A and A⁻¹ both have integer entries, then det A = ±1

The question: prove that the determinant of an invertible matrix `A` is `±1` when all the entries of `A` and `A⁻¹` are integers. Stated for integer `n × n` matrices `A`, `B` with `AB = I`. `det A · det B = det I = 1` in `ℤ`, so `det A` is a unit of `ℤ`.

Source: https://math.stackexchange.com/questions/1740507
-/

namespace OMA.S_mse_1740507

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ), A * B = 1 → A.det = 1 ∨ A.det = -1 := by
  sorry

end OMA.S_mse_1740507
