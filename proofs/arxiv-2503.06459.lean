import OMAStatements.S_arxiv_2503_06459

-- Credit: @ehsanmok

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have h1 : Real.exp (-z) < 1 := by
    have := Real.exp_lt_exp.mpr (show -z < 0 by linarith)
    simpa using this
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hle1 : 1 - Real.exp (-z) ≤ 1 := by
    have := Real.exp_pos (-z); linarith
  have hlog : Real.log (1 - Real.exp (-z)) ≤ 0 := Real.log_nonpos hpos.le hle1
  rw [abs_of_nonpos hlog]
  rcases le_or_gt 1 z with h | h
  · apply le_max_of_le_left
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hm1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hz1 : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hb : Real.exp (-1) ≤ 1 - Real.exp (-z) := by linarith
    have := Real.log_le_log (Real.exp_pos _) hb
    rw [Real.log_exp] at this
    linarith
  · apply le_max_of_le_right
    have hez : 1 + z ≤ Real.exp z := by
      have := Real.add_one_le_exp z; linarith
    have hprod : Real.exp (-z) * Real.exp z = 1 := by
      rw [← Real.exp_add]; simp
    have hb : z / 2 ≤ 1 - Real.exp (-z) := by
      have hEp : 0 < Real.exp z := Real.exp_pos z
      have hE : 0 < Real.exp (-z) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left hez hE.le]
    have hl := Real.log_le_log (by positivity) hb
    have h2 : Real.log (2 / z) = - Real.log (z / 2) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    linarith
