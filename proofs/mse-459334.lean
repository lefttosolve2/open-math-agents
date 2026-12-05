import OMAStatements.S_mse_459334
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_459334.main := by
  intro a
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 360).mp
  push_cast
  have key : ∀ x : ZMod 360, x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - 4) = 0 := by decide +kernel
  exact key _
