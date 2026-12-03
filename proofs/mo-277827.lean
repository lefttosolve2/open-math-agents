import OMAStatements.S_mo_277827

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  simp_rw [mul_add, Real.exp_add]
  rw [integral_mul_const, integral_gaussian, mul_comm]
  <;> ring
