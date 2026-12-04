import OMAStatements.S_mse_2853434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2853434.main := by
  intro n M N hne h3 h2 hu
  have key : (M - N) * (M ^ 2 + N ^ 2) = 0 := by
    have e : (M - N) * (M ^ 2 + N ^ 2) = (M ^ 3 - N ^ 3) + (M * N ^ 2 - N * M ^ 2) := by noncomm_ring
    rw [e, h3, h2, sub_self, sub_self, add_zero]
  exact hne (sub_eq_zero.mp ((IsUnit.mul_left_eq_zero hu).mp key))
