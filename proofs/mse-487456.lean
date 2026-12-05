import OMAStatements.S_mse_487456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_487456.main := by
  intro a b c ha hb hc h
  have e1 : 1 / a - 1 = (b + c) / a := by
    field_simp
    linarith
  have e2 : 1 / b - 1 = (c + a) / b := by
    field_simp
    linarith
  have e3 : 1 / c - 1 = (a + b) / c := by
    field_simp
    linarith
  rw [e1, e2, e3, div_mul_div_comm, div_mul_div_comm]
  first
    | rw [le_div_iff₀ (by positivity)]
    | rw [le_div_iff (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
