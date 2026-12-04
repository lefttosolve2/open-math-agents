import OMAStatements.S_mse_1007825
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1007825.main := by
  intro p k n hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n
