import OMAStatements.S_mse_2016411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2016411.main := by
  intro a b c ha hb hc
  have hx : 0 < Real.log a := Real.log_pos ha
  have hy : 0 < Real.log b := Real.log_pos hb
  have hz : 0 < Real.log c := Real.log_pos hc
  have key : ∀ p q : ℝ, 0 < p → 0 < q → p / q + q / p ≥ 2 := by
    intro p q hp hq
    rw [ge_iff_le, div_add_div _ _ hq.ne' hp.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (p - q)]
  have ha0 : a ≠ 0 := (lt_trans one_pos ha).ne'
  have hb0 : b ≠ 0 := (lt_trans one_pos hb).ne'
  have hc0 : c ≠ 0 := (lt_trans one_pos hc).ne'
  simp only [Real.logb]
  rw [Real.log_mul hb0 hc0, Real.log_mul ha0 hc0, Real.log_mul ha0 hb0]
  generalize Real.log a = x at *
  generalize Real.log b = y at *
  generalize Real.log c = z at *
  rw [add_div, add_div, add_div]
  linarith [key y x hy hx, key z x hz hx, key z y hz hy]
