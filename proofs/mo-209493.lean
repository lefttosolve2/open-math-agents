import OMAStatements.S_mo_209493

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  dsimp only
  have hS : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hS]
  refine ⟨by norm_num [Matrix.det_fin_two], by norm_num [Matrix.det_fin_two], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · simp [pow_two]
  · intro M
    simp
