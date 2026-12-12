import OMAStatements.S_mse_1017885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1017885.main := by
  intro n
  have h := (show 11 ≡ 1 [MOD 5] by decide).pow n
  rw [one_pow] at h
  exact h.trans (by decide)
