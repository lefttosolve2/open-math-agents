import OMAStatements.S_mo_220490
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  constructor
  · intro h
    have h' : P * P + (P * Q + (Q * P + Q * Q)) = P + Q := by
      rw [← h]
      noncomm_ring
    rw [hP, hQ] at h'
    grind
  · intro h
    calc
      (P + Q) * (P + Q) = P * P + (P * Q + (Q * P + Q * Q)) := by
        simp [Matrix.add_mul, Matrix.mul_add, add_assoc]
        abel
      _ = P + Q := by grind
