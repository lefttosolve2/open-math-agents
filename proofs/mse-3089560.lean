import OMAStatements.S_mse_3089560

open OMA.S_mse_3089560

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [label]
    split <;> omega
  · intro i j hi hj hij
    simp only [label] at hij
    split at hij <;> split at hij <;> omega
  · intro v hv
    by_cases h : 2 * v ≤ n
    · refine ⟨2 * v, h, ?_⟩
      have he : (2 * v) % 2 = 0 := by omega
      rw [label, if_pos he]
      omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      have ho : (2 * (n - v) + 1) % 2 ≠ 0 := by omega
      rw [label, if_neg ho]
      omega
  · intro i hi
    by_cases h : i % 2 = 0
    · have hnext : (i + 1) % 2 ≠ 0 := by omega
      simp only [label]
      rw [if_neg hnext, if_pos h]
      have heq :
          ((n - (i + 1) / 2 : ℕ) : ℤ) - (i / 2 : ℕ) = (n - i : ℕ) := by
        omega
      rw [heq]
      simp
    · have hnext : (i + 1) % 2 = 0 := by omega
      simp only [label]
      rw [if_pos hnext, if_neg h]
      have heq :
          (((i + 1) / 2 : ℕ) : ℤ) - ((n - i / 2 : ℕ) : ℤ) =
            -((n - i : ℕ) : ℤ) := by
        omega
      rw [heq]
      simp
