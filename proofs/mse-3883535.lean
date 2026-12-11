import OMAStatements.S_mse_3883535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3883535.main := by
  intro A ht
  have hcot : Real.cot A = 1 / Real.tan A := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]
  rw [hcot]
  set t := Real.tan A with htdef
  have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hden : (1 - 1 / t) / t + (1 / t) ^ 3 ≠ 0 := by
    have e : (1 - 1 / t) / t + (1 / t) ^ 3 = (t ^ 2 - t + 1) / t ^ 3 := by
      first
      | (field_simp; ring)
      | field_simp
    rw [e]
    exact div_ne_zero hq.ne.symm (pow_ne_zero 3 ht)
  rw [eq_div_iff hden]
  first
  | (field_simp; ring)
  | field_simp
