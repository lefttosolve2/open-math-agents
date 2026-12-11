import OMAStatements.S_mse_1151366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1151366.main := by
  intro a b c h ha hb
  exact (Int.isCoprime_iff_gcd_eq_one.2 h).mul_dvd ha hb
