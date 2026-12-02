import OMAStatements.S_mo_98704

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]
  refine ⟨U, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · intro heq
    have h01 := congrFun (congrFun heq (0, 1)) (0, 1)
    simp only [OMA.S_mo_98704.averaged, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_prod_type, U,
      Matrix.diagonal_apply, smul_eq_mul] at h01
    norm_num [Complex.I_sq] at h01
