import OMAStatements.S_mse_2622967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2622967.main := by
  intro x y z hx hy hz hs h
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have hs' : (x : ℚ) + y + z = 0 := by exact_mod_cast hs
  have h2 : (x : ℚ) * y + y * z + z * x = 0 := by
    have e : (1 / (x : ℚ) + 1 / y + 1 / z) * (x * y * z) = y * z + x * z + x * y := by
      field_simp <;> ring
    rw [h, zero_mul] at e
    linarith
  have hz2 : (z : ℚ) = -x - y := by linarith
  rw [hz2] at h2
  have hx2 : 0 < (x : ℚ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx'))
  nlinarith [sq_nonneg ((x : ℚ) + y), sq_nonneg (y : ℚ)]
