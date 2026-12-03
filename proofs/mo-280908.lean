import OMAStatements.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d h1 h2 h3 h4
  unfold OMA.S_mo_280908.cr
  have e1 : a - c ≠ 0 := sub_ne_zero.mpr h1
  have e2 : b - d ≠ 0 := sub_ne_zero.mpr h2
  have e3 : a - d ≠ 0 := sub_ne_zero.mpr h3
  have e4 : b - c ≠ 0 := sub_ne_zero.mpr h4
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero e3 e4) (mul_ne_zero e2 e1))]
  ring
