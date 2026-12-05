import OMAStatements.S_mo_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  · simp [Matrix.det_fin_two]
  · constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simpa using h01
    · intro h
      rw [h]
