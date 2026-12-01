import OMAStatements.S_mo_345970



open OMA.S_mo_345970

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k ≤ 2
    · interval_cases k <;>
        norm_num [bernoulliHalf, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero]
    · have hk0' : 0 ≠ k := by omega
      have hk1' : 1 ≠ k := by omega
      have hk2' : 2 ≠ k := by omega
      have hsum : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
          if i + j = k then bernoulliHalf i * bernoulliHalf j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j hj
        simp at hi
        simp at hj
        interval_cases i <;> interval_cases j <;>
          simp [hk0', hk1', hk2']
      rw [hsum]
      simp [binomPMF, hk]
  · intro k
    by_cases hk : k ≤ 1
    · interval_cases k <;>
        norm_num [bernoulliHalf, binomPMF, Finset.sum_range_succ, Finset.sum_range_zero]
    · have hk0' : 0 ≠ k := by omega
      have hk1' : 1 ≠ k := by omega
      have hsum : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
          if i * j = k then bernoulliHalf i * bernoulliHalf j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j hj
        simp at hi
        simp at hj
        interval_cases i <;> interval_cases j <;>
          simp [hk0', hk1']
      rw [hsum]
      simp [binomPMF, hk]
  · have h : ∀ k ∉ Finset.range 2, bernoulliHalf k = 0 := by
      intro k hk
      simp at hk
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [bernoulliHalf, hk0, hk1]
    rw [tsum_eq_sum (s := Finset.range 2) h]
    norm_num [bernoulliHalf, Finset.sum_range_succ, Finset.sum_range_zero]
  · intro k
    simp only [bernoulliHalf]
    split_ifs <;> norm_num
  · constructor <;> simp [bernoulliHalf]
  · funext k
    by_cases hk : k ≤ 1
    · interval_cases k <;> norm_num [binomPMF, bernoulliHalf]
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      simp [binomPMF, bernoulliHalf, hk, hk0, hk1]
