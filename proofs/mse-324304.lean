import OMAStatements.S_mse_324304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_324304.main := by
  intro a b c d m n hf hg hh x
  have e1 := hg 0
  have e2 := hh 0
  by_cases ha : a = 1
  · subst ha
    have hb : b ≠ 0 := hf.resolve_left (by norm_num)
    have hc : c = 1 := by
      have h1 : b * (c - 1) = 0 := by linear_combination (-1 : ℝ) * e1
      have h2 := (mul_eq_zero.mp h1).resolve_left hb
      linarith
    have hm : m = 1 := by
      have h1 : b * (m - 1) = 0 := by linear_combination (-1 : ℝ) * e2
      have h2 := (mul_eq_zero.mp h1).resolve_left hb
      linarith
    subst hc
    subst hm
    ring
  · have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    have key : (a - 1) * (c * n + d - (m * d + n)) = 0 := by
      linear_combination (c - 1) * e2 - (m - 1) * e1
    have h3 := (mul_eq_zero.mp key).resolve_left ha'
    linear_combination h3
