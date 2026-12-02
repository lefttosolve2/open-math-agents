import OMAStatements.S_mo_454742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac h1 h2 h3 h4
  have hx : (a - c) * x = d - b := by linear_combination h1 - h2
  have hy : (a - c) * y = d - b := by linear_combination h3 - h4
  have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
  exact mul_left_cancel₀ hne (hx.trans hy.symm)
