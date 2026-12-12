import OMAStatements.S_mse_2049448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2049448.main := by
  constructor
  · exact ⟨4, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    have hb' : b = 10 - a := by linarith
    subst hb'
    have hq : 0 ≤ a ^ 3 - 22 * a ^ 2 + 108 * a + 216 := by
      nlinarith [mul_nonneg ha.le (sq_nonneg (a - 10)), mul_nonneg ha.le hb.le]
    have e : 3456 - a ^ 2 * (10 - a) ^ 3 = (a - 4) ^ 2 * (a ^ 3 - 22 * a ^ 2 + 108 * a + 216) := by ring
    nlinarith [mul_nonneg (sq_nonneg (a - 4)) hq]
