import OMAStatements.S_mo_354645
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x hdf hbc
  simp_rw [mul_assoc, integral_const_mul]
  simp_rw [← mul_assoc, integral_mul_const]
  simp_rw [mul_assoc, integral_const_mul]