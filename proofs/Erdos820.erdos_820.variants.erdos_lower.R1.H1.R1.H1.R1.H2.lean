import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

/-! Proof of Chebyshev's lower bound `y ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p` for large `y`. -/

-- Credit: @soccer1902

open Filter

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hpow : Real.sqrt (Real.sqrt x) ^ 4 = x := by
    have h1 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt hs1.le
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    calc Real.sqrt (Real.sqrt x) ^ 4
        = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [h1]
      _ = x := h2
  have hlog : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]
    norm_num
  have hle := Real.log_le_sub_one_of_pos hs2
  linarith

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  rw [OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2, eventually_atTop]
  refine ⟨10 ^ 8, fun y hy => ?_⟩
  rw [← Chebyshev.theta_eq_sum_primesLE_log y]
  have hge := Chebyshev.theta_ge y
  have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
  have hy_ge : (10 ^ 8 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hsq_ge : (10 ^ 4 : ℝ) ≤ Real.sqrt (y : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 4)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hq_ge : (10 ^ 2 : ℝ) ≤ Real.sqrt (Real.sqrt (y : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsq_nonneg : 0 ≤ Real.sqrt (y : ℝ) := Real.sqrt_nonneg _
  have hq_nonneg : 0 ≤ Real.sqrt (Real.sqrt (y : ℝ)) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (Real.sqrt (y : ℝ)) * Real.sqrt (Real.sqrt (y : ℝ)) = Real.sqrt (y : ℝ) :=
    Real.mul_self_sqrt hsq_nonneg
  have hsq2 : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) :=
    Real.mul_self_sqrt hy_pos.le
  have hlogy : Real.log (y : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (y : ℝ)) :=
    log_le_four_rpow_quarter hy_pos
  have hlog1 : Real.log ((y : ℝ) + 1) ≤ Real.log (2 * (y : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog2y : Real.log (2 * (y : ℝ)) = Real.log 2 + Real.log (y : ℝ) :=
    Real.log_mul (by norm_num) hy_pos.ne'
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (1 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  have hterm1 : Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤ (4 / 100 : ℝ) * (y : ℝ) := by
    have h1 : Real.sqrt (y : ℝ) * Real.log (y : ℝ) ≤
        4 * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ))) := by
      nlinarith
    have h2 : 100 * (Real.sqrt (y : ℝ) * Real.sqrt (Real.sqrt (y : ℝ))) ≤ (y : ℝ) := by
      have hmul : 100 * Real.sqrt (Real.sqrt (y : ℝ)) ≤ Real.sqrt (y : ℝ) := by
        nlinarith [hq2]
      nlinarith [hsq2]
    linarith
  have hterm2 : Real.log ((y : ℝ) + 1) ≤ (1 / 100 : ℝ) * (y : ℝ) := by
    have hq_le : Real.sqrt (Real.sqrt (y : ℝ)) ≤ (y : ℝ) / 10 ^ 6 := by
      have h1 : 10 ^ 6 * Real.sqrt (Real.sqrt (y : ℝ)) ≤
          Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) := by
        nlinarith [hq2, hsq_ge, hq_ge]
      linarith [hsq2]
    linarith
  nlinarith
