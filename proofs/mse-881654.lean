import OMAStatements.S_mse_881654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_881654.main := by
  intro n K _ A hn h
  rw [Matrix.det_adjugate, h]
  apply zero_pow
  simp
  omega
