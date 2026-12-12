import OMAStatements.S_mse_124927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_124927.main := by
  refine ⟨by norm_num, ?_⟩
  intro n h
  have h' : ((n : ℤ) + 10) ∣ (n : ℤ) ^ 3 + 100 := by exact_mod_cast h
  have h900 : ((n : ℤ) + 10) ∣ 900 := by
    have hs := dvd_sub (dvd_mul_right ((n : ℤ) + 10) ((n : ℤ) ^ 2 - 10 * n + 100)) h'
    have e : ((n : ℤ) + 10) * ((n : ℤ) ^ 2 - 10 * n + 100) - ((n : ℤ) ^ 3 + 100) = 900 := by ring
    rwa [e] at hs
  have hle := Int.le_of_dvd (by norm_num) h900
  omega
