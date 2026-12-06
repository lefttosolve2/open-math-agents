import OMAStatements.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold OMA.S_mse_3089560.label
    split <;> omega
  · intro i j hi hj h
    unfold OMA.S_mse_3089560.label at h
    split at h <;> split at h <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      have he : (2 * v) % 2 = 0 := by omega
      rw [OMA.S_mse_3089560.label, if_pos he]
      omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      have ho : (2 * (n - v) + 1) % 2 ≠ 0 := by omega
      rw [OMA.S_mse_3089560.label, if_neg ho]
      omega
  · intro i hi
    unfold OMA.S_mse_3089560.label
    by_cases h : i % 2 = 0
    · have hs : (i + 1) % 2 ≠ 0 := by omega
      rw [if_neg hs, if_pos h]
      have hd : ((n - (i + 1) / 2 : ℕ) : ℤ) - (i / 2 : ℕ) =
          ((n - i : ℕ) : ℤ) := by omega
      rw [hd]
      simp
    · have hs : (i + 1) % 2 = 0 := by omega
      rw [if_pos hs, if_neg h]
      have hd : (((i + 1) / 2 : ℕ) : ℤ) - (n - i / 2 : ℕ) =
          -((n - i : ℕ) : ℤ) := by omega
      rw [hd, Int.natAbs_neg]
      simp
