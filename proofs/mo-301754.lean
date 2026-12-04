import OMAStatements.S_mo_301754
import Mathlib

open OMA.S_mo_301754


theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1 : (0:ℝ) < 1 + a := by linarith
  constructor
  · intro h
    rcases le_or_gt 0 (g+w) with hw | hw
    · rw [max_eq_right hw] at h
      rw [if_pos (by nlinarith [mul_nonneg ha hw])]
      rw [eq_div_iff h1.ne']; linarith
    · rw [max_eq_left hw.le, mul_zero, add_zero] at h
      rw [if_neg (by linarith)]; exact h
  · intro h
    split_ifs at h with hfg
    · have hgw : g + w = (f+g)/(1+a) := by rw [h]; field_simp; ring
      have hgw' : 0 ≤ g + w := by rw [hgw]; exact div_nonneg hfg h1.le
      rw [max_eq_right hgw', h]; field_simp; ring
    · rw [h, max_eq_left (by linarith), mul_zero, add_zero]
