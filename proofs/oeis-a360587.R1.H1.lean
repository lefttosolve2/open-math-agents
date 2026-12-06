import OMAReductions.R_oeis_a360587_R1

-- Step oeis-a360587.R1.H1: hypothesis H1 of reduction oeis-a360587.R1
-- Credit: @Whiteoak789
-- H1 := ∀ k : ℕ, 1 ≤ k → k ≤ 40 →     2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))

theorem OMA.mem_digits_of_div (i : ℕ) : ∀ N : ℕ, N / 10 ^ i % 10 = 2 → 2 ∈ Nat.digits 10 N := by
  induction i with
  | zero =>
    intro N h
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hN]
    simp only [pow_zero, Nat.div_one] at h
    simp [h]
  | succ i ih =>
    intro N h
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hN]
    apply List.mem_cons_of_mem
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k h1 h40
  interval_cases k
  · exact OMA.mem_digits_of_div 9 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 9 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 12 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 8 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 8 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 14 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 14 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 9 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 26 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 8 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 12 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 23 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 19 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 10 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 13 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 16 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 8 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 12 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 13 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 19 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 21 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 14 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 37 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 13 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 11 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 35 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 24 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 7 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
  · exact OMA.mem_digits_of_div 18 _ (by simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num)
