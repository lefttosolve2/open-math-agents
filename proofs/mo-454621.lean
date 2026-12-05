import OMAStatements.S_mo_454621
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  dsimp
  let r : ℝ := Real.sqrt 2
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr2 : r ^ 2 = 2 := by
    dsimp [r]
    have h : (0 : ℝ) ≤ 2 := by norm_num
    exact (Real.sq_sqrt h)
  have hr1 : 1 < r := by nlinarith
  have hrlt2 : r < 2 := by nlinarith
  have ht0 : 0 < r - 1 := by linarith
  have ht1 : r - 1 < 1 := by linarith
  have heq : r - 1 = 1 / (2 + (r - 1)) := by
    field_simp
    nlinarith
  by_contra h_c; push_neg at h_c
  grind
