import OMAStatements.S_mo_345970

open OMA.S_mo_345970
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [bernoulliHalf, binomPMF, Finset.sum_range_succ]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF, hk, hk0.symm, hk1.symm, hk2.symm]
  · intro k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [bernoulliHalf, binomPMF, Finset.sum_range_succ]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [Finset.sum_range_succ, bernoulliHalf, binomPMF, hk, hk0.symm, hk1.symm]
  · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · norm_num [bernoulliHalf]
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [bernoulliHalf, hb.1, hb.2]
  · intro k
    by_cases h0 : k = 0
    · simp [bernoulliHalf, h0]
    · by_cases h1 : k = 1
      · simp [bernoulliHalf, h0, h1]
      · simp [bernoulliHalf, h0, h1]
  · constructor <;> simp [bernoulliHalf]
  · funext k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [binomPMF, bernoulliHalf]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [binomPMF, bernoulliHalf, hk, hk0, hk1]
