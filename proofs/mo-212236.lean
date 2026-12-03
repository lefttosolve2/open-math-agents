import OMAStatements.S_mo_212236

namespace OMA.P_mo_212236

theorem solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by
    have := hh 0 le_rfl 0
    simpa using this
  have hmid : (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f (-x) ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) :=
    hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, h0] at hmid
  linarith [hn x, hn (-x)]

end OMA.P_mo_212236

theorem OMA.solution : type_of% @OMA.S_mo_212236.main :=
  OMA.P_mo_212236.solution
