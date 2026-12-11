import OMAStatements.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := fun q a x _ h hx =>
  ⟨fun e => Nat.eq_zero_of_dvd_of_lt (h.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e)) hx, by rintro rfl; simp⟩
