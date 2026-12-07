import OMAStatements.S_mse_3382679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3382679.main := by
  intro K _ n A B
  have e : (A - B) * (A + B) = A ^ 2 - B ^ 2 + (A * B - B * A) := by noncomm_ring
  rw [e]
  constructor
  · intro h
    rw [h, sub_self, add_zero]
  · intro h
    have h2 : A * B - B * A = 0 := by
      calc A * B - B * A = (A ^ 2 - B ^ 2 + (A * B - B * A)) - (A ^ 2 - B ^ 2) := by abel
        _ = 0 := by rw [h, sub_self]
    exact sub_eq_zero.mp h2
