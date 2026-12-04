import OMAStatements.S_mo_267503

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have hseries := Real.summable_one_div_nat_pow (p := 2) |>.2 (by norm_num)
    simpa only [div_pow, one_pow, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 hseries
  · intro hseries
    have hlower : ∀ᶠ n : ℕ in Filter.atTop, (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hnReal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hratio : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
        apply (le_div_iff₀ (by positivity)).2
        linarith
      calc
        (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hratio 2
    have hzero : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto hseries.tendsto_atTop_zero hlower
    norm_num at hzero
