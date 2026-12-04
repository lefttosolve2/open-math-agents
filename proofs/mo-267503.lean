import OMAStatements.S_mo_267503

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have h1 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun n => ?_
    push_cast
    rw [one_div_pow]
  · intro hsum
    have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2)
        Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / 4) (by norm_num)
    let n : ℕ := max N 1
    have hnN : N ≤ n := le_max_left N 1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 1
    have hlt := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hsq : (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
      nlinarith
    linarith
