import OMAStatements.S_mse_3193879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3193879.main := by
  intro s h0 hs n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs n, ih]
    ring
