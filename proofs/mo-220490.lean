import OMAStatements.S_mo_220490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have e : (P + Q) * (P + Q) = P * P + Q * Q + (P * Q + Q * P) := by noncomm_ring
  rw [e, hP, hQ]
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]
