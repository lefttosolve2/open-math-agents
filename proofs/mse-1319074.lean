import OMAStatements.S_mse_1319074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1319074.main := by
  intro n
  have h := Nat.sub_dvd_pow_sub_pow 3 1 n
  simp only [one_pow] at h
  exact even_iff_two_dvd.2 h
