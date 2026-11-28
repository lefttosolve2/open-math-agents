import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1

-- Shorter inverse-square comparison for the proof by @MattGaiser in #35060.

open Real Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H2 := by
  intro c e hc he
  let L := fun j : ℕ => log (log ((4 : ℝ) ^ j))
  have hL : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  have ha : 0 < log (4 : ℝ) := log_pos (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_right
      ((log (4 : ℝ) ^ 2)⁻¹)) ?_
  filter_upwards [hL.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop he).comp hL).eventually_ge_atTop (2 / c),
    eventually_gt_atTop (0 : ℕ)] with j hj hpow hjpos
  change 2 / c ≤ L j ^ e at hpow
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hpow) hj.le
  rw [Real.norm_of_nonneg (exp_pos _).le]
  change exp (-c * L j ^ (1 + e)) ≤ _
  calc
    _ ≤ exp (-(2 * L j)) := by
      rw [exp_le_exp, add_comm (1 : ℝ) e, rpow_add_one hj.ne']
      nlinarith only [h]
    _ = _ := by
      have harg : 0 < (j : ℝ) * log 4 := mul_pos (by exact_mod_cast hjpos) ha
      rw [show 2 * L j = L j + L j by ring, exp_neg, exp_add,
        show L j = log ((j : ℝ) * log 4) by simp [L, log_pow], exp_log harg,
        ← pow_two, mul_pow, mul_inv_rev, mul_comm]
