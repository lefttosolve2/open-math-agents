import OMAStatements.S_mo_124417

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, fun h => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; rw [hk]; norm_num
  have : 2 * k = 1 := by exact_mod_cast h2
  omega
