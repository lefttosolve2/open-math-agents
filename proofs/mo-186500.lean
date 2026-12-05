import OMAStatements.S_mo_186500

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  open OMA.S_mo_186500 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · simp [A, Matrix.det_fin_two]
  · simp [B, Matrix.det_fin_two]
  · intro h; have := congrFun (congrFun h 0) 0; simp [B] at this
  · intro h; have := congrFun (congrFun h 0) 1; simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this
