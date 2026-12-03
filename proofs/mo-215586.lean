import OMAStatements.S_mo_215586

namespace OMA.P_mo_215586

open OMA.S_mo_215586

theorem solution : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
    IsUnit A.det → (A⁻¹*B).det * A.det = B.det := by
  intro n A B hA
  rw [Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Matrix.nonsing_inv_mul A hA, Matrix.det_one, one_mul]

end OMA.P_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := OMA.P_mo_215586.solution
