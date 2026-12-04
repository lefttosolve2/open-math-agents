import OMAStatements.S_mo_337009

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg h x y
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp (h (MonoidHom.mem_ker.mpr (hg x)))
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.mp (h (MonoidHom.mem_ker.mpr (hg y)))
  simpa only [map_mul] using congrArg f (mul_comm a b)
