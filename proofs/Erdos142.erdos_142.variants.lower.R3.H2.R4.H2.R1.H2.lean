import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1
open Filter Topology
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1.H2 := by
  intro d ε hd hε
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ε) d hd
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ) ^ ε)) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have h4 := (h1.comp h2).eventually (eventually_le_nhds (zero_lt_one' ℝ))
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => 1 / (j : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [h4, eventually_gt_atTop 0] with j hj hj0
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj0
  have hj' : ((j : ℝ) ^ ε) ^ (2 / ε) * Real.exp (-d * (j : ℝ) ^ ε) ≤ 1 := hj
  have e2 : ε * (2 / ε) = 2 := by field_simp
  have e : ((j : ℝ) ^ ε) ^ (2 / ε) = (j : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hjpos.le, e2, Real.rpow_two]
  rw [e] at hj'
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ (by positivity), mul_comm]
  exact hj'
