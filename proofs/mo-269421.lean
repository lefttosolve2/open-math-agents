import OMAStatements.S_mo_269421

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  intro R S
  have hR : R.det = -1 := by simp [R, Matrix.det_diagonal]
  have hS : S.det = -1 := by simp [S, Matrix.det_diagonal, Fin.prod_univ_three]
  refine ⟨?_, ?_, ?_, ?_, hR, hS, by rw [hR, hS]; norm_num⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
