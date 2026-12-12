import OMAStatements.S_mo_345970
open OMA.S_mo_345970

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | k <;> try rcases k with _ | k <;> try rcases k with _ | k
    all_goals norm_num [Finset.sum_range_succ, bernoulliHalf, binomPMF, Nat.choose] <;> omega
  · intro k
    rcases k with _ | k <;> try rcases k with _ | k
    all_goals norm_num [Finset.sum_range_succ, bernoulliHalf, binomPMF, Nat.choose] <;> omega
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · norm_num [Finset.sum_range_succ, bernoulliHalf]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [bernoulliHalf, show k ≠ 0 by omega, show k ≠ 1 by omega]
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · norm_num [bernoulliHalf]
  · funext k
    rcases k with _ | k <;> try rcases k with _ | k
    all_goals norm_num [binomPMF, bernoulliHalf, Nat.choose] <;> omega
