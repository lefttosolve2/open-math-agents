import OMAStatements.S_mo_212236
import Mathlib

-- f 0 = 0 by homogeneity with t = 0. Concavity at the midpoint of x and -x gives
-- (f x + f (-x)) / 2 <= f 0 = 0, and both values are nonnegative.

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl x
    rwa [zero_smul, zero_mul] at this
  have h : (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f (-x) ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) :=
    hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [h1, h0, smul_eq_mul, smul_eq_mul] at h
  linarith [hn x, hn (-x)]
