import OMAStatements.S_mse_960800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_960800.main := by
  intro m n x h hm hn
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm hn
