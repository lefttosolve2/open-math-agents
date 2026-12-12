import OMAStatements.S_mse_1227282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1227282.main := by
  intro A h0 hs
  apply Set.eq_univ_of_forall
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih
