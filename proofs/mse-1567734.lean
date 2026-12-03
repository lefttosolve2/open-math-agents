import OMAStatements.S_mse_1567734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1567734.main := by
  intro x y h
  have e1 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hne : Real.exp (x / 2) ≠ Real.exp (y / 2) := by
    intro h'
    apply h
    have := Real.exp_injective h'
    linarith
  have hpos : 0 < (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  rw [e1, e2, e3]
  nlinarith [hpos]
