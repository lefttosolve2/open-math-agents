import OMAStatements.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun b => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_150238.M, OMA.S_mo_150238.N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [OMA.S_mo_150238.N]
  · refine ⟨max 0 (-b + 1), le_max_left _ _, ?_⟩
    have hN : OMA.S_mo_150238.N (max 0 (-b + 1)) 0 0 = -(max 0 (-b + 1)) := by
      simp [OMA.S_mo_150238.N]
    rw [hN]
    linarith [le_max_right (0 : ℝ) (-b + 1)]
