import OMAStatements.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x _ hcop hx
  constructor
  · intro h
    have hdvd : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have hqx : q ∣ x := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact Nat.eq_zero_of_dvd_of_lt hqx hx
  · intro h
    simp [h]
