import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

/-! The cleared natural-number inequalities imply the real-valued limit. -/

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1.H1 := by
  intro h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hkpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsmall : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  obtain ⟨N, hN⟩ := h (k + 1) (by omega)
  refine Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩
  intro n hn
  have hnpos : 0 < (n : ℝ) ^ 3 := by
    have hn₀ : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
    positivity
  have hprod : (∏ m ∈ Finset.Icc n (n + 2), m) = n * (n + 1) * (n + 2) := by
    rw [show n + 2 = n + 1 + 1 by omega,
      Finset.prod_Icc_succ_top (a := n) (b := n + 1) (by omega) (fun m => m),
      Finset.prod_Icc_succ_top (a := n) (b := n) (by omega) (fun m => m)]
    simp only [Finset.Icc_self, Finset.prod_singleton]
  rw [hprod, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ((div_le_div_iff₀ hnpos hkpos).2 ?_) hsmall
  rw [one_mul, mul_comm]
  exact_mod_cast hN n ((le_max_left N 1).trans hn)
