import OMAStatements.S_mse_2396368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2396368.main := by
  intro a b x ha hb
  have h := mul_dvd_mul ha hb
  rw [← mul_pow, ← sq] at h
  exact (Nat.pow_dvd_pow_iff two_ne_zero).mp h
