import OMAStatements.S_mse_286695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_286695.main := by
  intro x y hx hy
  have h1 : (x + y) / 2 ≤ Real.exp ((x + y) / 2 - 1) := by linarith [Real.add_one_le_exp ((x + y) / 2 - 1)]
  have h2 : ((x + y) / 2) ^ 2 ≤ Real.exp ((x + y) / 2 - 1) ^ 2 := by gcongr
  have h3 : Real.exp ((x + y) / 2 - 1) ^ 2 = Real.exp (x + y - 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  nlinarith [mul_nonneg hx hy]
