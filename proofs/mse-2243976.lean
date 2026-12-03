import OMAStatements.S_mse_2243976
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2243976.main := by
  intro x hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h2 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have h3 : Real.sqrt x < Real.sqrt (x + 1) := Real.sqrt_lt_sqrt hx.le (by linarith)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt (x + 1) - Real.sqrt x)]
