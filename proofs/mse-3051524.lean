import OMAStatements.S_mse_3051524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3051524.main := by
  intro x y hxy
  have ha : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hb : Real.exp y = Real.exp (y / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hne : Real.exp (x / 2) ≠ Real.exp (y / 2) := by
    intro h
    apply hxy
    have := Real.exp_injective h
    linarith
  have h2 : 0 < (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
  rw [ha, hb, hm]
  nlinarith [h2]
