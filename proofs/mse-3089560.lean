import OMAStatements.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold OMA.S_mse_3089560.label
    split_ifs <;> omega
  · intro i j hi hj h
    unfold OMA.S_mse_3089560.label at h
    split_ifs at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      unfold OMA.S_mse_3089560.label
      rw [if_pos (by omega)]; omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold OMA.S_mse_3089560.label
      rw [if_neg (by omega)]; omega
  · intro i hi
    unfold OMA.S_mse_3089560.label
    split_ifs <;> omega
