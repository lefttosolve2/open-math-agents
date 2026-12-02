import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R3.H1 := by
  intro A B x N _ hB hx hN
  have arg : 4 ≤ max A 4 * x ^ B :=
    (le_max_right A 4).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx (by linarith)))
  have lower := Real.sum_le_exp_of_nonneg (x := 4) (by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at lower
  exact_mod_cast (show (50 : ℝ) ≤ N by linarith [(Real.exp_le_exp.mpr arg).trans hN])
