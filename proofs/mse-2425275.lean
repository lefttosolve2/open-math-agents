import OMAStatements.S_mse_2425275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2425275.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', pow_mul, pow_mul]
  exact dvd_trans (by norm_num) (sub_dvd_pow_sub_pow ((8 : ℤ) ^ 2) (5 ^ 2) (2 ^ m))
