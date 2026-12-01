import OMAStatements.S_mo_345785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have ha : dist (midpoint ℝ a b) a = dist a b / 2 := by
    rw [dist_midpoint_left]
    norm_num [div_eq_mul_inv]
    ring
  have hb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    rw [dist_midpoint_right]
    norm_num [div_eq_mul_inv]
    ring
  constructor
  · constructor
    · change dist (midpoint ℝ a b) a ≤ R
      linarith
    · change dist (midpoint ℝ a b) b ≤ R
      linarith
  · intro z hz
    have hz' : dist z (midpoint ℝ a b) ≤ R - dist a b / 2 := hz
    constructor
    · change dist z a ≤ R
      have ht := dist_triangle z (midpoint ℝ a b) a
      linarith
    · change dist z b ≤ R
      have ht := dist_triangle z (midpoint ℝ a b) b
      linarith
