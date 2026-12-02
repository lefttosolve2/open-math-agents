import OMAStatements.S_mse_994533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_994533.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring
