import OMAStatements.S_mse_80733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_80733.main := by
  intro G _ a n k hn hk
  rw [← hn]
  exact orderOf_dvd_of_pow_eq_one hk
