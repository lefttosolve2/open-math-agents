import OMAStatements.S_mo_356892

open OMA.S_mo_356892

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have factor_bounds (b : Bool) : 0 < factor b ∧ factor b ≤ 1 / 2 := by
    cases b <;> norm_num [factor]
  have half_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have bounds (n : ℕ) : 0 ≤ run choose r n ∧ run choose r n ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simpa only [run, pow_zero] using Set.mem_Icc.mp hr
    | succ n ih =>
      rw [run, pow_succ']
      obtain ⟨hpos, hle⟩ := factor_bounds (choose n)
      exact ⟨mul_nonneg hpos.le ih.1, mul_le_mul hle ih.2 ih.1 half_nonneg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact Set.mem_Icc.mpr
      ⟨(bounds n).1, (bounds n).2.trans (pow_le_one₀ half_nonneg (by norm_num))⟩
  · exact squeeze_zero (fun n => (bounds n).1) (fun n => (bounds n).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one half_nonneg (by norm_num))
  · intro hpos n
    induction n with
    | zero => exact hpos
    | succ n ih =>
      rw [run]
      exact mul_pos (factor_bounds (choose n)).1 ih
