import OMAStatements.S_mse_2442370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2442370.main := by
  intro n
  have h6 : 6 ∣ 7 ^ n - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 7 1 n
  refine ⟨h6, ?_⟩
  obtain ⟨k, hk⟩ := h6
  have h1 : 1 ≤ 7 ^ n := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ']
  generalize 7 ^ n = x at hk h1 ⊢
  omega
