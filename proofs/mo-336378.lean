import OMAStatements.S_mo_336378

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hpos : 0 < M + 1 := by linarith
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have hlt := (lt_div_iff₀ hpos).mp (hN i j hi hj)
  have hle := mul_le_mul_of_nonneg_left (show d₁ i j ≤ M + 1 by linarith [h₁ i j]) (h₀ i j)
  have hsq : (dh i j) ^ 2 < ε ^ 2 := (hint i j).trans_lt (hle.trans_lt hlt)
  by_contra! hge
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hge 2)) hsq
