import OMAStatements.S_mse_2469075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2469075.main := by
  intro p hp x h
  haveI := Fact.mk hp
  have h1 : (x : ZMod p) ^ 2 = (x : ZMod p) := by
    have h' := (ZMod.intCast_eq_intCast_iff (x ^ 2) x p).mpr h
    push_cast at h'
    exact h'
  have h2 : (x : ZMod p) * ((x : ZMod p) - 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    exact (ZMod.intCast_eq_intCast_iff x 0 p).mp (by simpa using h3)
  · right
    exact (ZMod.intCast_eq_intCast_iff x 1 p).mp (by simpa using sub_eq_zero.mp h3)
