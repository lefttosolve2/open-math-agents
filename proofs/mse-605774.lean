import OMAStatements.S_mse_605774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_605774.main := by
  intro n _ hn
  obtain ⟨k, rfl⟩ := hn
  have h : 10 ^ (k + k) = 100 ^ k := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [h]
  have h2 := Nat.sub_dvd_pow_sub_pow 100 1 k
  rw [one_pow] at h2
  exact dvd_trans (by norm_num) h2
