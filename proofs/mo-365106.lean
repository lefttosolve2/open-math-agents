import OMAStatements.S_mo_365106

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  refine ⟨?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · have h30 := congrFun (congrFun h 3) 0
    simp [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_four] at h30
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
