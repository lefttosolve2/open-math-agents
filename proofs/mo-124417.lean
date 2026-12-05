import OMAStatements.S_mo_124417

-- Problem: mo-124417
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have h2 : (2 * k : ℚ) = 1 := by
    rw [zsmul_eq_mul, mul_one] at hk
    rw [hk]
    norm_num
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega
