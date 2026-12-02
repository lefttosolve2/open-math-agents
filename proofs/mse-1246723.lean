import OMAStatements.S_mse_1246723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1246723.main := by
  intro p a n hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) n
