import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `RiemannHypothesis.robin_criterion_rhs...H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`)

Proves `θ(⌊H⌋₊) / (⌊H⌋₊ log ⌊H⌋₊) + (H - θ(H)) / (H log H) < 1 / log H + (1/5) / (√H log H)`
for all `H ≥ 1,000,000` to `∞`.
-/

namespace AuxRobinEndpointCancel

open Real Finset

lemma log4_le_two : Real.log 4 ≤ 2 := by
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h
    linarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hexp2
    _ = 2 := Real.log_exp 2

lemma log_ge_ten_of_ge_999999 {x : ℝ} (hx : 999999 ≤ x) : 10 ≤ Real.log x := by
  have hexp10 : Real.exp 10 ≤ 999999 := by
    have h2 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_bound (x := 1) (by norm_num) (n := 5) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
      rw [abs_le] at h
      norm_num at h
      linarith
    have hpow : (Real.exp 1) ^ (10 : ℕ) ≤ (3 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) h2 10
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
    _ ≤ Real.log 999999 := Real.log_le_log (Real.exp_pos 10) hexp10
    _ ≤ Real.log x := Real.log_le_log (by norm_num) hx

lemma log_sub_log_floor_le {H : ℝ} (hH : 1000000 ≤ H) :
    Real.log H - Real.log (⌊H⌋₊ : ℝ) ≤ 1 / ((⌊H⌋₊ : ℝ)) := by
  have hfl_gt : H - 1 < (⌊H⌋₊ : ℝ) := Nat.sub_one_lt_floor H
  have hfl_pos : 0 < (⌊H⌋₊ : ℝ) := by linarith
  have hH_pos : 0 < H := by linarith
  have hdiv : Real.log H - Real.log (⌊H⌋₊ : ℝ) = Real.log (H / (⌊H⌋₊ : ℝ)) :=
    (Real.log_div hH_pos.ne' hfl_pos.ne').symm
  rw [hdiv]
  have hle1 : Real.log (H / (⌊H⌋₊ : ℝ)) ≤ H / (⌊H⌋₊ : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hle2 : H / (⌊H⌋₊ : ℝ) - 1 ≤ 1 / (⌊H⌋₊ : ℝ) := by
    rw [div_sub_one hfl_pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) hfl_pos.le
  exact hle1.trans hle2

end AuxRobinEndpointCancel

open Real AuxRobinEndpointCancel in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro H hH
  set N : ℝ := (⌊H⌋₊ : ℝ)
  have hfl_gt : H - 1 < N := Nat.sub_one_lt_floor H
  have hfl_le : N ≤ H := Nat.floor_le (by linarith)
  have hN_ge : 999999 ≤ N := by linarith
  have hN_pos : 0 < N := by linarith
  have hH_pos : 0 < H := by linarith
  have hlogN_ge : 10 ≤ Real.log N := log_ge_ten_of_ge_999999 hN_ge
  have hlogN_pos : 0 < Real.log N := by linarith
  have hlogH_ge : 10 ≤ Real.log H := log_ge_ten_of_ge_999999 (by linarith)
  have hlogH_pos : 0 < Real.log H := by linarith
  have htheta_eq : Chebyshev.theta N = Chebyshev.theta H :=
    (Chebyshev.theta_eq_theta_coe_floor H).symm
  rw [htheta_eq]
  have htheta_nn : 0 ≤ Chebyshev.theta H := Chebyshev.theta_nonneg H
  have htheta_le : Chebyshev.theta H ≤ 2 * H := by
    calc Chebyshev.theta H ≤ Real.log 4 * H := Chebyshev.theta_le_log4_mul_x hH_pos.le
      _ ≤ 2 * H := mul_le_mul_of_nonneg_right log4_le_two hH_pos.le
  have halg : Chebyshev.theta H / (N * Real.log N) + (H - Chebyshev.theta H) / (H * Real.log H) =
      1 / Real.log H + Chebyshev.theta H * ((H * Real.log H - N * Real.log N) / (N * Real.log N * (H * Real.log H))) := by
    field_simp [hN_pos.ne', hlogN_pos.ne', hH_pos.ne', hlogH_pos.ne']
    ring
  rw [halg]
  suffices hsmall : Chebyshev.theta H * ((H * Real.log H - N * Real.log N) / (N * Real.log N * (H * Real.log H))) <
      (1 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) by linarith
  have hlog_diff : Real.log H - Real.log N ≤ 1 / N := log_sub_log_floor_le hH
  have hnum_le : H * Real.log H - N * Real.log N ≤ Real.log H + H / N := by
    have hsplit : H * Real.log H - N * Real.log N = (H - N) * Real.log N + H * (Real.log H - Real.log N) := by ring
    have h1 : (H - N) * Real.log N ≤ 1 * Real.log H := by
      have hHN : H - N ≤ 1 := by linarith
      have hlog_le : Real.log N ≤ Real.log H := Real.log_le_log hN_pos hfl_le
      nlinarith
    have h2 : H * (Real.log H - Real.log N) ≤ H / N := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlog_diff hH_pos.le
    linarith
  have hHN_rat : H / N ≤ 2 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  have hnum_le2 : H * Real.log H - N * Real.log N ≤ 2 * Real.log H := by linarith
  have hnum_nn : 0 ≤ H * Real.log H - N * Real.log N := by
    have hlog_le : Real.log N ≤ Real.log H := Real.log_le_log hN_pos hfl_le
    exact sub_nonneg.mpr (mul_le_mul hfl_le hlog_le hlogN_pos.le hH_pos.le)
  have hfrac_le : Chebyshev.theta H * ((H * Real.log H - N * Real.log N) / (N * Real.log N * (H * Real.log H))) ≤
      (4 : ℝ) / (N * Real.log N) := by
    have hprod_le : Chebyshev.theta H * (H * Real.log H - N * Real.log N) ≤ (2 * H) * (2 * Real.log H) :=
      mul_le_mul htheta_le hnum_le2 hnum_nn (by positivity)
    calc Chebyshev.theta H * ((H * Real.log H - N * Real.log N) / (N * Real.log N * (H * Real.log H)))
        = (Chebyshev.theta H * (H * Real.log H - N * Real.log N)) / (N * Real.log N * (H * Real.log H)) :=
          (mul_div_assoc _ _ _).symm
      _ ≤ ((2 * H) * (2 * Real.log H)) / (N * Real.log N * (H * Real.log H)) :=
          div_le_div_of_nonneg_right hprod_le (by positivity)
      _ = (4 : ℝ) / (N * Real.log N) := by
          field_simp [hN_pos.ne', hlogN_pos.ne', hH_pos.ne', hlogH_pos.ne']
          ring
  have hrpow : H ^ (-(1 / 2 : ℝ)) = (Real.sqrt H)⁻¹ := by
    rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsq_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsq_ge : 1000 ≤ Real.sqrt H := by
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hH_eq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
  have hstrict : (4 : ℝ) / (N * Real.log N) < (1 / 5 : ℝ) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) := by
    have hlogH_le : Real.log H ≤ 2 * Real.log N := by
      have : 1 / N ≤ 1 := div_le_one_of_le₀ (by linarith) hN_pos.le
      linarith
    have hN_ge_half : H / 2 ≤ N := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hgoal : (4 : ℝ) * (Real.sqrt H * Real.log H) < (1 / 5 : ℝ) * (N * Real.log N) := by
      have h1 : (4 : ℝ) * (Real.sqrt H * Real.log H) ≤ 8 * Real.sqrt H * Real.log N := by nlinarith
      have h2 : 8 * Real.sqrt H < (1 / 10 : ℝ) * H := by nlinarith
      have h3 : (1 / 10 : ℝ) * H * Real.log N ≤ (1 / 5 : ℝ) * (N * Real.log N) := by nlinarith
      nlinarith
    calc (4 : ℝ)
        = ((4 : ℝ) * (Real.sqrt H * Real.log H)) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) := by
          field_simp [hsq_pos.ne', hlogH_pos.ne']
      _ < ((1 / 5 : ℝ) * (N * Real.log N)) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) :=
          mul_lt_mul_of_pos_right hgoal (by positivity)
      _ = (1 / 5 : ℝ) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) * (N * Real.log N) := by ring
  exact hfrac_le.trans_lt hstrict
