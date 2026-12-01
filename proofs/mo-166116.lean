import OMAStatements.S_mo_166116

open OMA.S_mo_166116

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, v]
  · simp [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have hu1 := hu 1
    have hv1 := hv 1
    simp [u, v] at hu1 hv1
    rcases hu1 with rfl | hq1
    · exact hs rfl
    · rw [hq1, mul_zero] at hv1
      exact one_ne_zero hv1
