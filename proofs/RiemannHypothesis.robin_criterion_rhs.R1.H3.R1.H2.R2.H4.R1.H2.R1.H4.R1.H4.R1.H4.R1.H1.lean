import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Unconditional Proof of `RiemannHypothesis.robin_criterion_rhs...H4.R1.H1` (`0 sorryAx`, `H ≥ 10⁶ → ∞`)

Proves unconditionally for all `H ≥ 1,000,000` to `∞`:
1. Exact prime-log sum collapse to `(H - Chebyshev.theta H) / (H * log H)`,
2. Floor-discretization dominance `1 / ⌊H⌋₊ < (3 / 50) * (H ^ (-1/2) * (log H)⁻¹)`.
-/

namespace AuxRobinMertensChebyshevInf

open Real Finset
open scoped BigOperators

lemma log_1000_le_7 : Real.log 1000 ≤ 7 := by
  have hexp : (1000 : ℝ) ≤ Real.exp 7 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 16
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs
    norm_num at hs
    linarith
  calc Real.log 1000
      ≤ Real.log (Real.exp 7) := Real.log_le_log (by norm_num) hexp
    _ = 7 := Real.log_exp 7

lemma sqrt_mul_log_lt_floor {H : ℝ} (hH : 1000000 ≤ H) :
    Real.sqrt H * Real.log H < (3 / 50 : ℝ) * (⌊H⌋₊ : ℝ) := by
  set u : ℝ := Real.sqrt H
  have hu1000 : 1000 ≤ u := by
    dsimp [u]
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_pos : 0 < u := by linarith
  have hu2 : u ^ 2 = H := Real.sq_sqrt (by linarith)
  have hlogH : Real.log H = 2 * Real.log u := by
    rw [← hu2, Real.log_pow]
    ring
  have hlog_u : Real.log u ≤ 6 + u / 1000 := by
    have hsplit : Real.log u = Real.log 1000 + Real.log (u / 1000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    have hsub : Real.log (u / 1000) ≤ u / 1000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith [log_1000_le_7]
  have hprod_le : u * Real.log H ≤ 12 * u + u ^ 2 / 500 := by
    rw [hlogH]
    nlinarith
  have hfl_gt : H - 1 < (⌊H⌋₊ : ℝ) := Nat.sub_one_lt_floor H
  nlinarith

end AuxRobinMertensChebyshevInf

open Real Finset AuxRobinMertensChebyshevInf in
open scoped BigOperators in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro H hH
  have hH_pos : 0 < H := by linarith
  have hH_gt1 : 1 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos hH_gt1
  refine ⟨?_, ?_⟩
  · simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [← Chebyshev.theta_eq_sum_primesLE_log ⌊H⌋₊, ← Chebyshev.theta_eq_theta_coe_floor H]
    ring
  · have hfl_gt : H - 1 < (⌊H⌋₊ : ℝ) := Nat.sub_one_lt_floor H
    have hfl_pos : 0 < (⌊H⌋₊ : ℝ) := by linarith
    have hsq_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hrpow : H ^ (-(1 / 2 : ℝ)) = (Real.sqrt H)⁻¹ := by
      rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hmain := sqrt_mul_log_lt_floor hH
    have hden_pos : 0 < (⌊H⌋₊ : ℝ) * (Real.sqrt H * Real.log H) := by positivity
    rw [div_lt_iff₀ hfl_pos]
    calc (1 : ℝ)
        = (Real.sqrt H * Real.log H) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) := by
          field_simp [hsq_pos.ne', hlog_pos.ne']
      _ < ((3 / 50 : ℝ) * (⌊H⌋₊ : ℝ)) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) :=
          mul_lt_mul_of_pos_right hmain (by positivity)
      _ = (3 / 50 : ℝ) * ((Real.sqrt H)⁻¹ * (Real.log H)⁻¹) * (⌊H⌋₊ : ℝ) := by ring
