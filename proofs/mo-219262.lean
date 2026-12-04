import OMAStatements.S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hn hd
  have hr : (ζ ^ d) ^ N = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hn]
    simp
  simp_rw [pow_mul]
  rw [geom_sum_eq hd, hr]
  simp