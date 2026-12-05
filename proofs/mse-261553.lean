import OMAStatements.S_mse_261553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_261553.main := by
  intro a b h
  have h1 := h (-a)
  have h2 := h (-b)
  have e1 : -a + a = 0 := by ring
  have e2 : -b + b = 0 := by ring
  rw [e1, Int.floor_zero] at h1
  rw [e2, Int.floor_zero] at h2
  have k1 := Int.floor_eq_zero_iff.mp h1.symm
  have k2 := Int.floor_eq_zero_iff.mp h2
  linarith [k1.1, k2.1]
