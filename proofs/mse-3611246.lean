import OMAStatements.S_mse_3611246
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3611246.main := by
  rintro ⟨a, b, c, d, hab, hac, _, hbc, _, _, h3, h1⟩
  have h3z : (a : ℤ) ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := by exact_mod_cast h3
  have h1z : (a : ℤ) + b = c + d := by exact_mod_cast h1
  have hd : (d : ℤ) = a + b - c := by linarith
  rw [hd] at h3z
  have key : 3 * (((a : ℤ) + b) * (((a : ℤ) - c) * ((b : ℤ) - c))) = 0 := by
    linear_combination (-1 : ℤ) * h3z
  have hs : (a : ℤ) + b ≠ 0 := by omega
  have hac2 : (a : ℤ) - c ≠ 0 := by omega
  have hbc2 : (b : ℤ) - c ≠ 0 := by omega
  exact (mul_ne_zero (by norm_num) (mul_ne_zero hs (mul_ne_zero hac2 hbc2))) key
