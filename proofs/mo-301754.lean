import OMAStatements.S_mo_301754
import Mathlib

-- Case split on the sign of g + w; note (1 + a) * (g + w) = f + g when g + w >= 0,
-- and f + g = g + w when g + w < 0.

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1a : (0 : ℝ) < 1 + a := by linarith
  constructor
  · intro h
    rcases le_or_gt 0 (g + w) with hgw | hgw
    · rw [max_eq_right hgw] at h
      have hfg : 0 ≤ f + g := by nlinarith
      rw [if_pos hfg, eq_div_iff h1a.ne']
      linarith
    · rw [max_eq_left hgw.le] at h
      have hfg : ¬ (0 ≤ f + g) := by
        intro h0
        nlinarith
      rw [if_neg hfg]
      linarith
  · intro h
    by_cases hfg : 0 ≤ f + g
    · rw [if_pos hfg] at h
      have hw : w * (1 + a) = f - a * g := by
        rw [h]; field_simp
      have hgw : 0 ≤ g + w := by
        have : (g + w) * (1 + a) = f + g := by linarith
        by_contra hneg
        push_neg at hneg
        nlinarith
      rw [max_eq_right hgw]
      linarith
    · rw [if_neg hfg] at h
      have hgw : g + w ≤ 0 := by rw [h]; linarith [not_le.mp hfg]
      rw [max_eq_left hgw, h]
      ring
