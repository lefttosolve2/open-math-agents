import OMAReductions.R_oeis_a110096_R1

-- Step oeis-a110096.R1.H1: hypothesis H1 of reduction oeis-a110096.R1
-- Credit: @Whiteoak789
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 8 → 0 < a n

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n h1 h8
  have key : ∃ k, OMA.S_oeis_a110096.IsValid n k := by
    unfold OMA.S_oeis_a110096.IsValid
    interval_cases n
    · refine ⟨1, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨1, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨3, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨3, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨15, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨15, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨1605, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
    · refine ⟨1605, by norm_num, ?_⟩
      intro i hi
      simp only [Finset.mem_Icc] at hi
      obtain ⟨hi1, hi2⟩ := hi
      interval_cases i <;> norm_num
  unfold OMA.S_oeis_a110096.a
  rw [dif_pos key]
  classical
  exact (Nat.find_spec key).1

