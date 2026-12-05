import OMAStatements.S_mo_336378

namespace OMA.P_mo_336378

theorem solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (div_pos (sq_pos_of_pos hε) hM1)
  refine ⟨N, fun i j hi hj => ?_⟩
  have hd0 : d₀ i j < ε ^ 2 / (M + 1) := hN i j hi hj
  have hsq : (dh i j) ^ 2 < ε ^ 2 := by
    have hle1 : (dh i j) ^ 2 ≤ d₀ i j * d₁ i j := hint i j
    have hle2 : d₀ i j * d₁ i j ≤ d₀ i j * M := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
    have hle3 : d₀ i j * M ≤ d₀ i j * (M + 1) := by nlinarith [h₀ i j]
    have hlt4 : d₀ i j * (M + 1) < ε ^ 2 := by
      have := mul_lt_mul_of_pos_right hd0 hM1
      rwa [div_mul_cancel₀ _ hM1.ne'] at this
    linarith
  nlinarith [hh i j]

end OMA.P_mo_336378

theorem OMA.solution : type_of% @OMA.S_mo_336378.main :=
  OMA.P_mo_336378.solution
