import OMAStatements.S_mse_3089560

open OMA.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label
    split_ifs <;> omega
  · intro i j hi hj heq
    unfold label at heq
    split_ifs at heq <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      unfold label
      rw [if_pos (by omega)]
      omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold label
      rw [if_neg (by omega)]
      omega
  · intro i hi
    unfold label
    split_ifs <;> omega
