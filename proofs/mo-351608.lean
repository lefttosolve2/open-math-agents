import OMAStatements.S_mo_351608

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h00
    have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination h00
    have : Complex.I = 0 := by
      rcases mul_eq_zero.mp hI with h2 | hI0
      · norm_num at h2
      · exact hI0
    exact Complex.I_ne_zero this
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
    norm_num at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
    have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
    have : Complex.I = 0 := by
      rcases mul_eq_zero.mp hI with h2 | hI0
      · norm_num at h2
      · exact hI0
    exact Complex.I_ne_zero this
