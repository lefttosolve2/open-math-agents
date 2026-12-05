import OMAStatements.S_mo_301754
import Mathlib

/-!
Split on the sign of g + w (forward) or of f + g (backward). In each case the max is either
g + w or 0, and the equation becomes linear in w; 1 + a > 0 lets us divide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1 : (0 : ℝ) < 1 + a := by linarith
  constructor
  · intro h
    rcases le_or_gt 0 (g + w) with hgw | hgw
    · rw [max_eq_right hgw] at h
      have hfg : 0 ≤ f + g := by linarith [mul_nonneg ha hgw]
      rw [if_pos hfg, eq_div_iff h1.ne']
      linear_combination h
    · rw [max_eq_left hgw.le, mul_zero, add_zero] at h
      have hfg : ¬ 0 ≤ f + g := by linarith
      rw [if_neg hfg]
      exact h
  · intro h
    split_ifs at h with hfg
    · rw [eq_div_iff h1.ne'] at h
      have hgw : 0 ≤ g + w := by nlinarith
      rw [max_eq_right hgw]
      linear_combination h
    · rw [not_le] at hfg
      rw [max_eq_left (by linarith), mul_zero, add_zero]
      exact h
