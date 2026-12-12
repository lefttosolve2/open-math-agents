import OMAStatements.S_mse_3254924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3254924.main := by
  intro x y z hx hy hz
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;> rcases le_total z x with h3 | h3 <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1), sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x),
      mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hz hx]
