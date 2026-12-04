import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hperiod : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, Nat.mul_comm d N, pow_mul, hN, one_pow]
  simp only [pow_mul]
  have hprod := geom_sum_mul (ζ ^ d) N
  rw [hperiod, sub_self] at hprod
  exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hd)
