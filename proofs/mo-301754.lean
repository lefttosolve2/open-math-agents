import OMAStatements.S_mo_301754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1 : 0 < 1 + a := by linarith
  constructor
  · intro h
    rcases le_or_gt 0 (g + w) with hgw | hgw
    · rw [max_eq_right hgw] at h
      have hprod : 0 ≤ (1 + a) * (g + w) := mul_nonneg h1.le hgw
      have hfg : 0 ≤ f + g := by nlinarith
      rw [if_pos hfg, eq_div_iff h1.ne']
      linarith
    · rw [max_eq_left hgw.le] at h
      have hfg : ¬ (0 ≤ f + g) := by rw [not_le]; linarith
      rw [if_neg hfg]; linarith
  · intro h
    split_ifs at h with hfg
    · have hw : w * (1 + a) = f - a * g := by rw [h]; field_simp
      have hgw : 0 ≤ g + w := by
        have hmul : (g + w) * (1 + a) = f + g := by linarith
        by_contra hneg
        rw [not_le] at hneg
        have hlt : (g + w) * (1 + a) < 0 := mul_neg_of_neg_of_pos hneg h1
        linarith
      rw [max_eq_right hgw]; linarith
    · have hfg' : f + g < 0 := not_le.mp hfg
      have hgw : g + w ≤ 0 := by rw [h]; linarith
      rw [max_eq_left hgw, h]; ring
