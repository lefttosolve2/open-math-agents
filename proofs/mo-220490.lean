import OMAStatements.S_mo_220490
import Mathlib

open OMA.S_mo_220490

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have e : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [e]
  constructor
  · intro h
    exact add_left_cancel (h.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]
