import OMAStatements.S_mse_1450472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1450472.main := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  rw [show (2 : ZMod 3) = -1 from rfl, pow_succ]
  ring
