import OMAStatements.S_mo_376719

open OMA.S_mo_376719

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : bracket E F = H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  have hHE : bracket H E = (2 : ℂ) • E := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bracket, E, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hHF : bracket H F = (-2 : ℂ) • F := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [bracket, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hE : eta E = 0 := by simp [eta, E]
  have hF : eta F = 0 := by simp [eta, F]
  have hH : eta H = 1 := by simp [eta, H]
  refine ⟨hEF, hE, hF, hH, by rw [hEF, hH], ?_, ?_⟩
  · rw [hHE]; simp [eta, E]
  · rw [hHF]; simp [eta, F]
