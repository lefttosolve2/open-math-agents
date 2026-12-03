import OMAStatements.S_mo_212236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl x
    simpa using this
  have hmid := hc.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [← smul_add, add_neg_cancel, smul_zero]
  rw [hsum, h0, smul_eq_mul, smul_eq_mul] at hmid
  linarith [hn x, hn (-x)]
