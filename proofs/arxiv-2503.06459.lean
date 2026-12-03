import OMAStatements.S_arxiv_2503_06459

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  set u := 1 - Real.exp (-z) with hu
  have he1 : Real.exp (-z) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have he0 : 0 < Real.exp (-z) := Real.exp_pos _
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hez : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
  have hprod : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  have hlow : z / (1 + z) ≤ u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [abs_of_neg (Real.log_neg hu0 hu1), ← Real.log_inv]
  rcases le_or_gt z 1 with h | h
  · apply le_max_of_le_right
    apply Real.log_le_log (inv_pos.mpr hu0)
    rw [inv_le_comm₀ hu0 (by positivity)]
    calc (2 / z)⁻¹ = z / 2 := by rw [inv_div]
      _ ≤ z / (1 + z) := by apply div_le_div_of_nonneg_left hz.le (by linarith) (by linarith)
      _ ≤ u := hlow
  · apply le_max_of_le_left
    have : u⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hu0 (by norm_num)]
      calc (2:ℝ)⁻¹ ≤ z / (1 + z) := by rw [le_div_iff₀ (by linarith)]; linarith
        _ ≤ u := hlow
    calc Real.log u⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hu0) this
      _ ≤ 1 := by have := Real.log_two_lt_d9; linarith
