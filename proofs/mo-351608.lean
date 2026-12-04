import OMAStatements.S_mo_351608

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  have hI : Complex.I ≠ -Complex.I := by
    intro h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination h
    simp at this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact hI this
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    norm_num at this
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact hI this
