import OMAStatements.S_mse_3092180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3092180.main := by
  intro a r ha hr h1
  have ha' : a ≠ 0 := ha.ne'
  have hr' : r ≠ 0 := hr.ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hsq : 0 < (r - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr1))
  have e : 1 / (a * (a * r)) + 1 / (a * r ^ 2 * (a * r ^ 3)) - 2 * (1 / (a * r * (a * r ^ 3)) + 1 / (a * (a * r ^ 2)) - 1 / (a * (a * r ^ 3)))
      = (r - 1) ^ 2 * (r ^ 2 + 1) / (a ^ 2 * r ^ 5) := by
    field_simp
    ring
  have hpos : 0 < (r - 1) ^ 2 * (r ^ 2 + 1) / (a ^ 2 * r ^ 5) := div_pos (mul_pos hsq (by positivity)) (by positivity)
  rw [← e] at hpos
  linarith
