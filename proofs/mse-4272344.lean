import OMAStatements.S_mse_4272344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4272344.main := by
  intro a b n
  have h1 : a ^ 2 - b ^ 2 ∣ (a ^ 2) ^ n - (b ^ 2) ^ n := sub_dvd_pow_sub_pow _ _ _
  rw [← pow_mul, ← pow_mul] at h1
  exact dvd_trans (Dvd.intro (a - b) (by ring)) h1
