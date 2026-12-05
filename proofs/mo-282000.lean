import OMAStatements.S_mo_282000

-- Problem: mo-282000
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      have h' : b * c = 0 := by rw [← h, zero_mul]
      rcases mul_eq_zero.1 h' with hb | hc
      · exact ⟨0, 1, c, d, by simp, by simp [hb], by simp, by simp⟩
      · exact ⟨b, d, 0, 1, by simp, by simp, by simp [hc], by simp⟩
    · refine ⟨1, c / a, a, b, by simp, by simp, by field_simp, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
