import OMAStatements.S_mse_1093366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1093366.main := by
  intro a h0 hs n
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs, ih, pow_succ]
    ring
