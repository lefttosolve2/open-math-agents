import OMAStatements.S_mse_2628312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2628312.main := by
  intro a k n m ha hk hn
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast a (k * m), ← Real.rpow_natCast a m, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le]
  congr 1
  push_cast
  field_simp
