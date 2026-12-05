import OMAStatements.S_mo_371583

namespace OMA.P_mo_371583

open OMA.S_mo_371583

theorem solution : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℝ),
    A.transpose = A → B.transpose = B → B * C = 1 → C * B = 1 →
    (C * A).transpose * B = B * (C * A) := by
  intro n A B C hA hB hBC hCB
  have hC : C.transpose = C := by
    calc
      C.transpose = C.transpose * 1 := (Matrix.mul_one _).symm
      _ = C.transpose * (B * C) := by rw [hBC]
      _ = (C.transpose * B.transpose) * C := by rw [hB, Matrix.mul_assoc]
      _ = (B * C).transpose * C := by rw [Matrix.transpose_mul]
      _ = 1 * C := by rw [hBC, Matrix.transpose_one]
      _ = C := Matrix.one_mul _
  calc
    (C * A).transpose * B = A.transpose * C.transpose * B := by rw [Matrix.transpose_mul]
    _ = A * C * B := by rw [hA, hC]
    _ = A * (C * B) := Matrix.mul_assoc _ _ _
    _ = A := by rw [hCB, Matrix.mul_one]
    _ = (B * C) * A := by rw [hBC, Matrix.one_mul]
    _ = B * (C * A) := Matrix.mul_assoc _ _ _

end OMA.P_mo_371583

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := OMA.P_mo_371583.solution
