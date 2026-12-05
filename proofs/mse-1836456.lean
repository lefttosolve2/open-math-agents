import OMAStatements.S_mse_1836456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1836456.main := by
  intro x y hx hy
  have h1 := Real.add_one_le_exp ((x + y) / 2 - 1)
  have h3 : 0 ≤ (x + y) / 2 - 1 + 1 := by linarith
  have e : (x + y) / 2 - 1 + 1 = (x + y) / 2 := by ring
  rw [e] at h1 h3
  have h4 : ((x + y) / 2) ^ 2 ≤ Real.exp ((x + y) / 2 - 1) ^ 2 := pow_le_pow_left₀ h3 h1 2
  have h2 : Real.exp (x + y - 2) = Real.exp ((x + y) / 2 - 1) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  nlinarith [mul_nonneg hx hy]
