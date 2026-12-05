import OMAStatements.S_mo_282000

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst a
      have hb : b * c = 0 := by simpa using h.symm
      rcases mul_eq_zero.mp hb with hb | hc
      · subst b
        exact ⟨0, 1, c, d, by simp, by simp, by simp, by simp⟩
      · subst c
        exact ⟨b, d, 0, 1, by simp, by simp, by simp, by simp⟩
    · refine ⟨a, c, 1, b / a, by simp, ?_, by simp, ?_⟩
      · field_simp
      · field_simp
        simpa [mul_comm] using h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
