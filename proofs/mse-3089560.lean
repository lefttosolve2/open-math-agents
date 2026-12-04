import OMAStatements.S_mse_3089560

open OMA.S_mse_3089560 in
theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label
    split_ifs <;> omega
  · intro i j hi hj h
    unfold label at h
    split_ifs at h <;> omega
  · intro v hv
    by_cases hvn : v ≤ n / 2
    · refine ⟨2 * v, by omega, ?_⟩
      unfold label
      split_ifs <;> omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold label
      split_ifs <;> omega
  · intro i hi
    unfold label
    split_ifs <;> omega
