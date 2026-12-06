import OMAStatements.S_mo_219262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ h1 h2
  simp_rw [pow_mul]
  rw [geom_sum_eq h2, ← pow_mul, mul_comm, pow_mul, h1, one_pow, sub_self, zero_div]
