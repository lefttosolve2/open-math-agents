import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap 0 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap 1 2)
  have h : f (a * b) = f (b * a) := by rw [mul_comm]
  rw [map_mul, map_mul, ha, hb] at h
  revert h
  decide
