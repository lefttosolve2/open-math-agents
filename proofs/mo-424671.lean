import OMAStatements.S_mo_424671

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · intro t
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · decide