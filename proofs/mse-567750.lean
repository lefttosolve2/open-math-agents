import OMAStatements.S_mse_567750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_567750.main := by
  intro K V _ _ _ u v h h0
  have := LinearIndependent.pair_iff.mp h 1 1 (by simpa using h0)
  exact one_ne_zero this.1
