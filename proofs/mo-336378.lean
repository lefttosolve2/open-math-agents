import OMAStatements.S_mo_336378

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d0 d1 dh M hM h0 hh h1 hint hweak ε hε
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have hd0 := hN i j hi hj
  have hsq : (dh i j) ^ 2 < ε ^ 2 := by
    calc
      (dh i j) ^ 2 ≤ d0 i j * d1 i j := hint i j
      _ ≤ d0 i j * M := mul_le_mul_of_nonneg_left (h1 i j) (h0 i j)
      _ ≤ d0 i j * (M + 1) := by linarith [h0 i j]
      _ < (ε ^ 2 / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hd0 (by linarith)
      _ = ε ^ 2 := div_mul_cancel₀ _ (by linarith)
  nlinarith [hh i j]
