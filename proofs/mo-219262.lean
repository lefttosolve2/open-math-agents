import OMAStatements.S_mo_219262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ h1 hd
  simp_rw [pow_mul]
  rw [geom_sum_eq hd, ← pow_mul, mul_comm, pow_mul, h1, one_pow, sub_self, zero_div]
