import OMAStatements.S_mo_345970

open OMA.S_mo_345970

theorem OMA.solution : type_of% @OMA.S_mo_345970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | _ | k
    all_goals simp [Finset.sum_range_succ, binomPMF, bernoulliHalf, Nat.choose]
    all_goals norm_num
  · intro k
    rcases k with _ | _ | k
    all_goals simp [Finset.sum_range_succ, binomPMF, bernoulliHalf, Nat.choose]
    all_goals norm_num
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, bernoulliHalf]; norm_num
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [bernoulliHalf, show b ≠ 0 by omega, show b ≠ 1 by omega]
  · intro k
    unfold bernoulliHalf
    split_ifs <;> norm_num
  · simp [bernoulliHalf]
  · funext k
    rcases k with _ | _ | k
    all_goals simp [binomPMF, bernoulliHalf]
    all_goals norm_num
