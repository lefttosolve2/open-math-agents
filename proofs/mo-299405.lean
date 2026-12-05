import OMAStatements.S_mo_299405

open OMA.S_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  let K := Real.log (Real.sqrt (2 * Real.pi))
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hl (y : ℝ) : Real.log (density y) = -K - y^2/2 := by
    rw [density, Real.log_div (Real.exp_ne_zero _) hs, Real.log_exp]
    dsimp only [K]
    ring
  simp only [hl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div]
  change (n : ℝ) * -K - _ = -(n : ℝ) * K - _
  ring
