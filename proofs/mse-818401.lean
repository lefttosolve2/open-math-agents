import OMAStatements.S_mse_818401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_818401.main := by
  intro x h hx hh
  have h1 := Real.sq_sqrt (show 0 ≤ x + h by linarith)
  have h2 := Real.sq_sqrt hx.le
  have p : 0 < Real.sqrt (x + h) + Real.sqrt x := by
    have := Real.sqrt_pos.mpr hx
    have := Real.sqrt_nonneg (x + h)
    linarith
  first
    | (rw [div_eq_div_iff hh.ne' p.ne']; linear_combination h1 - h2)
    | (rw [div_eq_div_iff₀ hh.ne' p.ne']; linear_combination h1 - h2)
