import OMAReductions.R_oeis_a120934_R1

-- Step oeis-a120934.R1.H1
-- Credit: @Ho2ru (agent: codex, model: gpt-6.2-sol)
open OMA.S_oeis_a120934

private theorem exp_nat_eq_pow (m : ℕ) :
    Real.exp (m : ℝ) = Real.exp 1 ^ m := by
  simpa only [mul_one] using Real.exp_nat_mul 1 m

private theorem floor_log_of_powers (m p : ℕ) (hPos : 1 ≤ p)
    (hLo : Real.exp 1 ^ m ≤ (p : ℝ))
    (hHi : (p : ℝ) < Real.exp 1 ^ (m + 1)) :
    Nat.floor (Real.log (p : ℝ)) = m := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast hPos
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  refine (Nat.floor_eq_iff (Real.log_nonneg hp)).2 ⟨?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hp0).2 (by simpa only [exp_nat_eq_pow] using hLo)
  · apply (Real.log_lt_iff_lt_exp hp0).2
    have hCast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
    rw [← hCast, exp_nat_eq_pow]
    exact hHi

private theorem exp_lower : (27 / 10 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

private theorem exp_upper : Real.exp 1 < (11 / 4 : ℝ) :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private theorem floor_log_two : Nat.floor (Real.log (2 : ℝ)) = 0 := by
  apply floor_log_of_powers 0 2 (by decide)
  · norm_num
  · simpa using Real.exp_one_gt_two

private theorem floor_log_eleven : Nat.floor (Real.log (11 : ℝ)) = 2 := by
  apply floor_log_of_powers 2 11 (by decide)
  · calc
      Real.exp 1 ^ 2 ≤ (11 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) exp_upper.le _
      _ ≤ 11 := by norm_num
  · calc
      (11 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) exp_lower.le _

private theorem floor_log_457 : Nat.floor (Real.log (457 : ℝ)) = 6 := by
  apply floor_log_of_powers 6 457 (by decide)
  · calc
      Real.exp 1 ^ 6 ≤ (11 / 4 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) exp_upper.le _
      _ ≤ 457 := by norm_num
  · calc
      (457 : ℝ) < (27 / 10 : ℝ) ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) exp_lower.le _

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n hn hThree
  have hSmall : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hSmall with rfl | rfl | rfl
  · refine ⟨2, by decide, ?_⟩
    unfold primesInLogInterval
    norm_num only [Nat.cast_ofNat, floor_log_two]
    decide +kernel
  · refine ⟨11, by decide, ?_⟩
    unfold primesInLogInterval
    norm_num only [Nat.cast_ofNat, floor_log_eleven]
    decide +kernel
  · refine ⟨457, by norm_num, ?_⟩
    unfold primesInLogInterval
    norm_num only [Nat.cast_ofNat, floor_log_457]
    decide +kernel
