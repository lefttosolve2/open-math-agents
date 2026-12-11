import OMAStatements.S_mo_126697

theorem OMA.solution : type_of% @OMA.S_mo_126697.main := fun p hp ⟨f⟩ => by
  have h := map_natCast f p
  rw [ZMod.natCast_self, map_zero, eq_comm, ZMod.natCast_eq_zero_iff] at h
  nlinarith [Nat.le_of_dvd hp.pos h, hp.two_le]
