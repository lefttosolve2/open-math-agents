import OMAStatements.S_mo_132869

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  constructor
  · intro h
    have hb (n : ℕ) : Real.sqrt (1 + (Real.pi*(n : ℝ))^2) ≤ 4*((n : ℝ) + 1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg n)
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi*(n : ℝ)) hπ 2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hs : Summable (fun n : ℕ => 1 / (4 * ((n : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun n => one_div_le_one_div_of_le (by positivity) (hb n)) h
    have ht : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      refine (hs.mul_left (4 : ℝ)).congr fun n => ?_
      field_simp
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.cast_add] using ht
  · have hprime : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
      have h2 := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
      simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr h2
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hprime
    intro n
    apply one_div_le_one_div_of_le (by positivity)
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hπ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
        (Nat.cast_nonneg n)
      have hd : (n : ℝ) + 1 ≤ Real.pi*(n : ℝ) := by linarith
      exact (pow_le_pow_left₀ (by positivity) hd 2).trans (le_add_of_nonneg_left zero_le_one)
