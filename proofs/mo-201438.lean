import OMAStatements.S_mo_201438

open OMA.S_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have hexp :
      (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 - 2 * t) • P + (t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_mul, mul_sub, mul_sub, hP, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin]
