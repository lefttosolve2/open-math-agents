import OMAStatements.S_mse_1987010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1987010.main := by
  intro m hm f q
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have h : q = m • (q / m) := by
    rw [nsmul_eq_mul]
    field_simp
  rw [h, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
