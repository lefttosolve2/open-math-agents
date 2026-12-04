import OMAStatements.S_mo_430534

-- Problem: mo-430534
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  have hq1 : OMA.S_mo_430534.IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) 1 1 (-1) := by
    unfold OMA.S_mo_430534.IsQZ
    refine ⟨by simp, by simp, fun i j hij => ?_, by simp, by simp⟩
    have hne : i ≠ j := (ne_of_lt hij).symm
    simp [hne]
  have hq2 : OMA.S_mo_430534.IsQZ (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 1 := by
    unfold OMA.S_mo_430534.IsQZ
    refine ⟨by simp, by simp, fun i j hij => ?_, by simp, by simp⟩
    have hne : i ≠ j := (ne_of_lt hij).symm
    simp [hne]
  have o1 : OMA.S_mo_430534.objective (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (-1) = 0 := by
    norm_num [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
  have o2 : OMA.S_mo_430534.objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 8 := by
    norm_num [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, hq1, ?_⟩
    rw [h, o1]
    norm_num
  · refine ⟨1, 1, 1, 1, hq2, ?_⟩
    rw [o2]
    exact fun h' => h h'.symm
