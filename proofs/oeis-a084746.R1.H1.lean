import OMAReductions.R_oeis_a084746_R1

-- Step oeis-a084746.R1.H1: hypothesis H1 of reduction oeis-a084746.R1
-- Credit: @richardhazinski-create
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 10 → ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime

theorem OMA.solution : OMA.R_oeis_a084746_R1.H1 := by
  unfold OMA.R_oeis_a084746_R1.H1
  intro n h2 h10
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
