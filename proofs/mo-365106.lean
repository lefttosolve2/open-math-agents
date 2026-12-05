import OMAStatements.S_mo_365106

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro h; have := congrFun (congrFun h 3) 0; simp [X, pow_two, Matrix.mul_apply, Fin.sum_univ_four] at this)
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_four])
