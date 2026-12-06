import OMAStatements.S_mse_1833998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1833998.main := by
  intro 𝕜 E _ _ _ _ A hA x hx
  have h := hA (A x) x
  rw [hx, inner_zero_left] at h
  exact inner_self_eq_zero.mp h.symm
