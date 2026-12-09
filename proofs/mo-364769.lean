import OMAStatements.S_mo_364769
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_364769.main := by
  intro B P Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two] at this
