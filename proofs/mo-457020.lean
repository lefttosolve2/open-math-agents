import OMAStatements.S_mo_457020

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k h
  have hab : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn (fun r : ℝ => -(1 + r) / r ^ (2 * k + 1))
      (Set.uIcc (1 / 2) 1) := by
    refine ((continuous_const.add continuous_id).neg.continuousOn).div
      (continuous_id.pow _).continuousOn ?_
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have hpos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    exact pow_ne_zero _ hpos.ne'
  have hinv : IntervalIntegrable (fun r : ℝ => (r - 1)⁻¹)
      MeasureTheory.volume (1 / 2) 1 := by
    refine (h.mul_continuousOn hc).congr_uIoo ?_
    intro r hr
    rw [Set.uIoo_of_le hab] at hr
    have hpos : 0 < r := lt_trans (by norm_num) hr.1
    have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr.2)
    have hadd : 1 + r ≠ 0 := by positivity
    change r ^ (2 * k + 1) / (1 - r ^ 2) * (-(1 + r) / r ^ (2 * k + 1)) = (r - 1)⁻¹
    rw [show 1 - r ^ 2 = -(r - 1) * (1 + r) by ring]
    field_simp [hpos.ne', hsub, hadd]
  rcases intervalIntegrable_sub_inv_iff.mp hinv with heq | hmem
  · norm_num at heq
  · exact hmem (Set.mem_uIcc_of_le hab le_rfl)
