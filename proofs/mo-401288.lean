import OMAStatements.S_mo_401288

open OMA.S_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro A hA
    have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    have h' : A 1 1 = -A 0 0 := by linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H, h']
