import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1

-- Problem: Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H2
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by
  intro c η hc hη
  have hbase : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  set M₀ : ℕ := max 4 (Nat.ceil (Real.exp (2 * (4 / c) ^ (1 / η))))
  rw [Filter.eventually_atTop]
  refine ⟨M₀, fun m hm => ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left 4 _) hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsqrt : Real.sqrt (m : ℝ) ≤ (m : ℝ) * Real.log 2 := by
    have h2 : (2 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt hm4
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hmpos.le
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
  have hlog_pow : Real.log ((2 : ℝ) ^ m) = (m : ℝ) * Real.log 2 := Real.log_pow 2 m
  have hll_ge : Real.log (m : ℝ) / 2 ≤ Real.log (Real.log ((2 : ℝ) ^ m)) := by
    rw [hlog_pow, ← Real.log_sqrt hmpos.le]
    exact Real.log_le_log hsqrt_pos hsqrt
  have hL_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hL_ge : 2 * (4 / c) ^ (1 / η) ≤ Real.log (m : ℝ) := by
    have hexp_le : Real.exp (2 * (4 / c) ^ (1 / η)) ≤ (m : ℝ) := by
      have h1 : Real.exp (2 * (4 / c) ^ (1 / η)) ≤
          (Nat.ceil (Real.exp (2 * (4 / c) ^ (1 / η))) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (2 * (4 / c) ^ (1 / η))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans (le_max_right 4 _) hm
      exact le_trans h1 h2
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hlog
  have hhalf_ge : (4 / c) ^ (1 / η) ≤ Real.log (m : ℝ) / 2 := by linarith
  have hpow_ge : 4 / c ≤ (Real.log (m : ℝ) / 2) ^ η := by
    have hr := Real.rpow_le_rpow (by positivity) hhalf_ge hη.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one] at hr
    exact hr
  have h1eta_ge : 2 * Real.log (m : ℝ) ≤ c * Real.log (Real.log ((2 : ℝ) ^ m)) ^ (1 + η) := by
    have hmono : (Real.log (m : ℝ) / 2) ^ (1 + η) ≤ Real.log (Real.log ((2 : ℝ) ^ m)) ^ (1 + η) :=
      Real.rpow_le_rpow (by positivity) hll_ge (by linarith)
    have hsplit : (Real.log (m : ℝ) / 2) ^ (1 + η) =
        (Real.log (m : ℝ) / 2) * (Real.log (m : ℝ) / 2) ^ η := by
      rw [add_comm, Real.rpow_add_one (by positivity), mul_comm]
    have hmul : 2 * Real.log (m : ℝ) ≤ c * ((Real.log (m : ℝ) / 2) * (Real.log (m : ℝ) / 2) ^ η) := by
      have hc4 : (4 : ℝ) ≤ c * (Real.log (m : ℝ) / 2) ^ η := by
        have := (div_le_iff₀ hc).mp hpow_ge
        linarith
      have := mul_le_mul_of_nonneg_right hc4 (show (0 : ℝ) ≤ Real.log (m : ℝ) / 2 by positivity)
      linarith
    calc 2 * Real.log (m : ℝ)
        ≤ c * (Real.log (m : ℝ) / 2) ^ (1 + η) := by rwa [hsplit]
      _ ≤ c * Real.log (Real.log ((2 : ℝ) ^ m)) ^ (1 + η) :=
            mul_le_mul_of_nonneg_left hmono hc.le
  calc Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ m)) ^ (1 + η))
      ≤ Real.exp (-(2 * Real.log (m : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (2 * Real.log (m : ℝ)))⁻¹ := Real.exp_neg _
    _ = ((m : ℝ) ^ 2)⁻¹ := by
          congr 1
          rw [show 2 * Real.log (m : ℝ) = Real.log (m : ℝ) + Real.log (m : ℝ) by ring,
            Real.exp_add, Real.exp_log hmpos, sq]
