import OMAStatements.S_mo_98704

open OMA.S_mo_98704 Matrix
open scoped Kronecker

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]
  have hun : U.conjTranspose * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.I_mul_I]
  have hnu : U * U.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.I_mul_I]
  refine ⟨U, hun, hnu, fun h => ?_⟩
  have h' := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    A (0, 1) (0, 1)) h
  simp [averaged, U, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Complex.star_def, Complex.I_mul_I] at h'
