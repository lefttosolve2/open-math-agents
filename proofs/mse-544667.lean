import OMAStatements.S_mse_544667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_544667.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have b0 : 0 ≤ 1 - 1 / x := by
    rw [sub_nonneg, div_le_one hx0]
    exact hx
  have b1 : 1 - 1 / x ≤ Real.exp (-1 / x) := by
    have := Real.add_one_le_exp (-1 / x)
    have e : -1 / x + 1 = 1 - 1 / x := by ring
    linarith
  calc (1 - 1 / x) ^ x ≤ (Real.exp (-1 / x)) ^ x := Real.rpow_le_rpow b0 b1 hx0.le
    _ = Real.exp (-1) := by
      rw [← Real.exp_mul]
      congr 1
      first | field_simp | (field_simp; ring)
