import OMAReductions.R_oeis_a086920_R1

-- Step oeis-a086920.R1.H1: hypothesis H1 of reduction oeis-a086920.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 7 → 0 < a n

theorem OMA.solution : OMA.R_oeis_a086920_R1.H1 := by
  intro n h1 h7
  have key : ∃ k, 0 < k ∧ (OMA.S_oeis_a086920.followedByOne k n).Prime := by
    interval_cases n
    · exact ⟨1, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨3, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨2, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨3, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨3, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨3, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
    · exact ⟨3, by norm_num, by norm_num [OMA.S_oeis_a086920.followedByOne, OMA.S_oeis_a086920.repeated, Finset.sum_range_succ]⟩
  exact (Nat.sInf_mem key).1

