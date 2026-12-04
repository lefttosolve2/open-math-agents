import OMAStatements.S_mo_212236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have h := hh 0 le_rfl x
    rw [zero_smul, zero_mul] at h
    exact h
  have hcc := hc.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have harg : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [harg, h0, smul_eq_mul, smul_eq_mul] at hcc
  have h1 := hn x
  have h2 := hn (-x)
  linarith
