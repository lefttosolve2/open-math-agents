import OMAStatements.S_mo_103974
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk h x hx
  by_contra hn
  push_neg at hn
  have h1 : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp]; simp; exact hn
  have h2 : ‖Complex.exp (-((k:ℂ) * x))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
    exact mul_nonneg hk.le hn
  have e : x = -(a + b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))) := by
    linear_combination hx
  have h3 : ‖b * Complex.exp (-x)‖ ≤ ‖b‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
  have h4 : ‖c * Complex.exp (-((k:ℂ) * x))‖ ≤ ‖c‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h2
  have h5 := Complex.abs_re_le_norm (b * Complex.exp (-x))
  have h6 := Complex.abs_re_le_norm (c * Complex.exp (-((k:ℂ) * x)))
  have h7 := neg_abs_le (b * Complex.exp (-x)).re
  have h8 := neg_abs_le (c * Complex.exp (-((k:ℂ) * x))).re
  have : x.re = -(a.re + (b * Complex.exp (-x)).re + (c * Complex.exp (-((k:ℂ) * x))).re) := by
    conv_lhs => rw [e]
    simp
  linarith
