import OMAStatements.S_mo_240288

theorem OMA.solution : type_of% @OMA.S_mo_240288.main := by
  intro ξ n hn
  obtain ⟨j, k, hk0, hkn, h⟩ := Real.exists_int_int_abs_mul_sub_le ξ hn
  exact ⟨j, k, hk0, hkn, by simpa using h⟩
