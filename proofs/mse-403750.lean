import OMAStatements.S_mse_403750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403750.main := by
  intro x l hx hl
  have hs := Real.sq_sqrt hl.le
  have e : x + l / x - 2 * Real.sqrt l = (x - Real.sqrt l) ^ 2 / x := by
    rw [eq_div_iff hx.ne', sub_mul, add_mul, div_mul_cancel₀ l hx.ne']
    linear_combination -hs
  rw [ge_iff_le, ← sub_nonneg, e]
  positivity
