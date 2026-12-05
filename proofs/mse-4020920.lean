import OMAStatements.S_mse_4020920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4020920.main := by
  intro c d r s _ _ hrs hr hs
  have hc : c = r ^ 2 + r * s + s ^ 2 := by
    have h : (r - s) * (r ^ 2 + r * s + s ^ 2 - c) = 0 := by linear_combination hr - hs
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (sub_eq_zero.1 h) hrs
    · linarith
  subst hc
  linear_combination -hr
