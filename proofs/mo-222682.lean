import OMAStatements.S_mo_222682

-- Problem: mo-222682
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases h : a + d = 0
  · exfalso
    have h6 : (2:ℂ) = 0 := by linear_combination -h5 - h1 + a*h
    norm_num at h6
  · have hb : b = 0 := by
      rcases mul_eq_zero.1 h2 with hb | hb
      · exact hb
      · exact absurd hb h
    have hc : c = 0 := by
      rcases mul_eq_zero.1 h3 with hc | hc
      · exact hc
      · exact absurd hc h
    have had : a = d := by
      have : (a - d) * (a + d) = 0 := by linear_combination h1 - h4
      rcases mul_eq_zero.1 this with h' | h'
      · exact sub_eq_zero.1 h'
      · exact absurd h' h
    have ha : a * a = 1 := by rw [hb] at h1; linear_combination h1
    rcases mul_self_eq_one_iff.1 ha with h' | h'
    · left; exact ⟨h', hb, hc, by rw [← had]; exact h'⟩
    · right; exact ⟨h', hb, hc, by rw [← had]; exact h'⟩
