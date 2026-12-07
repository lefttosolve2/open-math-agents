import OMAStatements.S_mse_3481593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3481593.main := by
  intro K _ n A B h
  have h1 : A * (1 + B) = 1 := by
    rw [mul_add, mul_one]
    rw [eq_sub_iff_add_eq] at h
    exact h
  constructor
  · intro hB
    have e : (1 + B) * (1 - B + B ^ 2) = 1 := by
      have e0 : (1 + B) * (1 - B + B ^ 2) = 1 + B ^ 3 := by noncomm_ring
      rw [e0, hB, add_zero]
    calc A = A * ((1 + B) * (1 - B + B ^ 2)) := by rw [e, mul_one]
      _ = A * (1 + B) * (1 - B + B ^ 2) := by rw [mul_assoc]
      _ = 1 - B + B ^ 2 := by rw [h1, one_mul]
  · intro hA
    have e : A * (1 + B) = 1 + B ^ 3 := by
      rw [hA]
      noncomm_ring
    rw [h1] at e
    calc B ^ 3 = (1 + B ^ 3) - 1 := by abel
      _ = 1 - 1 := by rw [← e]
      _ = 0 := sub_self 1
