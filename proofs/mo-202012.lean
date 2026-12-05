import OMAStatements.S_mo_202012

-- Problem: mo-202012
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (Real.log 3 / Real.log 2) * (1 + K / Real.log 2) =
      (Real.log 3 * (Real.log 2 + K)) / (Real.log 2)^2 := by
    field_simp
  rw [e, lt_div_iff₀ (by positivity)] at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
  nlinarith
