import OMAStatements.S_mo_212236
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl 0
    simpa using this
  have hmid : (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f (-x) ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) :=
    hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, h0, smul_eq_mul, smul_eq_mul] at hmid
  linarith [hn x, hn (-x)]
