import OMAStatements.S_mo_132869

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  constructor
  · intro hs
    have htail := (summable_nat_add_iff 1).2 hs
    have hscaled :
        Summable (fun n : ℕ => (1 / (1 + Real.pi)) * (1 / ((n + 1 : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ htail
      intro n
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
      apply (Real.sqrt_le_left (by positivity)).2
      have hn_sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)^2 := one_le_pow₀ hn
      have hpi_sq : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ)^2 := by positivity
      nlinarith only [hn_sq, hpi_sq]
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).1
    exact (summable_mul_left_iff (by positivity : (1 / (1 + Real.pi)) ≠ 0)).1 hscaled
  · have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    refine (summable_nat_add_iff 1).1 ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      ((summable_nat_add_iff 1).2 hs)
    intro n
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ Real.pi * ((n + 1 : ℕ) : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi hn.le
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ hn.le hn_le 2).trans (le_add_of_nonneg_left zero_le_one)
