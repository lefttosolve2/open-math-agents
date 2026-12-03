import OMAStatements.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hp hL
  have hpos : 0 < L := Real.pi_pos.trans hp
  constructor
  · have h : Real.pi / L < 1 := (div_lt_one hpos).2 hp
    have h₀ : 0 ≤ Real.pi / L := by positivity
    nlinarith
  · intro n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : L ≤ (n : ℝ) * Real.pi :=
      hL.le.trans (mul_le_mul_of_nonneg_right hn' Real.pi_pos.le)
    have h : 1 ≤ (n : ℝ) * Real.pi / L := (one_le_div hpos).2 hm
    nlinarith
