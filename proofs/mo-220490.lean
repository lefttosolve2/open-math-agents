import OMAStatements.S_mo_220490
import Mathlib

-- Expand (P+Q)^2 = P + P*Q + Q*P + Q using P^2 = P and Q^2 = Q; the sum is
-- idempotent exactly when the cross terms cancel.

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    rw [mul_add, add_mul, add_mul, hP, hQ]
    abel
  rw [h]
  constructor
  · intro h1
    exact add_eq_left.mp h1
  · intro h1
    rw [h1, add_zero]
