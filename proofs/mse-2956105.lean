import OMAStatements.S_mse_2956105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2956105.main := by
  intro a b ha hb r hr
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact (Real.rpow_lt_rpow_iff ha.le hb.le hr').symm
