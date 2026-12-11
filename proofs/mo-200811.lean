import OMAStatements.S_mo_200811

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_200811.main := fun μ _ Z hZ m hm => by
  rw [le_div_iff₀ hm, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => Nat.cast_nonneg _) hZ m
