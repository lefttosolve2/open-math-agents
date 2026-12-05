import OMAStatements.S_mo_182360

-- Problem: mo-182360
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨hb, ha, hd', hc'⟩ := hcon
    have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by
      rcases mul_eq_zero.1 hd' with h1 | h1
      · linarith
      · exact h1
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 hc' with h1 | h1
      · linarith
      · exact h1
    rw [ha, hb0, hc0, hd0] at h
    norm_num at h
  · linear_combination (a^2+b^2) * Real.cos_sq_add_sin_sq t
  · linear_combination (c^2+d^2) * Real.cos_sq_add_sin_sq (k*t)
