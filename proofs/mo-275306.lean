import OMAStatements.S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := fun a N ha0 ha1 hN => by
  rw [integral_rpow (.inl (by linarith)), integral_rpow (.inl (by linarith)), show -a + 1 = 1 - a by ring,
    show 1 - a + 1 = 2 - a by ring, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    show 2 - a = 1 + (1 - a) by ring, Real.rpow_add hN, Real.rpow_one]
  have : 1 - a ≠ 0 := by linarith
  have : 1 + (1 - a) ≠ 0 := by linarith
  field_simp; ring
