import OMAStatements.S_mo_58182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  simp only [Complex.exp_nat_mul]
  rw [geom_sum_Ico' hc (show N ≤ N + M + 1 by omega)]
  field_simp [sub_ne_zero.mpr hc, sub_ne_zero.mpr (Ne.symm hc)] <;> ring
