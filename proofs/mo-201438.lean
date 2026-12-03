import OMAStatements.S_mo_201438

namespace OMA.P_mo_201438
open OMA.S_mo_201438

theorem solution : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
    P * P = P →
    Matrix.trace ((P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (P - t • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (1 - 2 * t) * Matrix.trace P + t ^ 2 * n := by
  intro n P t hP
  have hexp : (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) * (P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 - 2 * t) • P + (t ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, smul_smul, sub_smul, one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
  simp only [smul_eq_mul]

end OMA.P_mo_201438

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := OMA.P_mo_201438.solution
