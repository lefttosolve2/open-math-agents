import OMAStatements.S_mse_730037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_730037.main := by
  intro R _ _ r a b k hp ha h
  exact hp.pow_dvd_of_dvd_mul_left k ha h
