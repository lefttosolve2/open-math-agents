import OMAStatements.S_mo_474694
import Mathlib

-- `det A ^ 2 = det (A Aᵀ) = 1` and `det A ^ 2 = det (-1) = (-1)^m`, so `(-1)^m = 1`;
-- for odd `m` this gives `2 = 0`.

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A h1 hsq
  have e1 : A.det ^ 2 = 1 := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [sq]; exact this
  have e2 : A.det ^ 2 = (-1) ^ m := by
    have := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one] at this
    rw [sq]; exact this
  rcases Nat.even_or_odd m with h | h
  · exact h
  · rw [e2, h.neg_one_pow] at e1
    exfalso; apply h2
    linear_combination -e1
