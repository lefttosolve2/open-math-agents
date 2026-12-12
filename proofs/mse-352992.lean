import OMAStatements.S_mse_352992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_352992.main := by
  intro R _ a b ha hab
  have h : a * (b * a - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, hab, one_mul, mul_one, sub_self]
  exact sub_eq_zero.mp (ha _ h)
