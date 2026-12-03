import OMAStatements.S_mo_401288

open Matrix OMA.S_mo_401288 in
theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · intro A h
    have hdiag : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H] <;> linear_combination hdiag
