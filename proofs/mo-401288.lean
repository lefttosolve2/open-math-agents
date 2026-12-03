import OMAStatements.S_mo_401288

open OMA.S_mo_401288 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · intro A htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H]
    linear_combination htr
