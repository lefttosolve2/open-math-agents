import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

namespace V51SchoenfeldConstRob
open Real Finset

private lemma log2_ge_v51 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma log4pi_ge_v51 : (253 / 100 : ℝ) ≤ Real.log (4 * Real.pi) := by
  have qa := Real.sum_range_le_log_div (x := (57 / 257 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at qa
  have qc : (8 : ℝ) * (157 / 100) ≤ 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have qd := Real.log_le_log (by norm_num : (0 : ℝ) < 8 * (157 / 100)) qc
  rw [Real.log_mul (by norm_num) (by norm_num)] at qd
  have qb : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [qb] at qd
  linarith [log2_ge_v51]

set_option maxRecDepth 2048 in
private lemma harm256_le_v51 : (harmonic 256 : ℝ) ≤ (15311 / 2500 : ℝ) := by
  have qb : harmonic 256 ≤ (15311 / 2500 : ℚ) := by decide +kernel
  have qa : (harmonic 256 : ℝ) ≤ ((15311 / 2500 : ℚ) : ℝ) := Rat.cast_mono qb
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at qa
  exact qa

private lemma robin_zero_sum_const_le :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ (1 / 20 : ℝ) := by
  have qb := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : ℝ) - Real.log (256 : ℝ) at qb
  have qa : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [qa] at qb
  linarith [harm256_le_v51, log2_ge_v51, log4pi_ge_v51]

private lemma scalar_bound_300k {H : ℝ} (hH : 300000 ≤ H) :
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) <
      (3 / 40 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  have h0 : 0 < H := by linarith
  have h1 : 1 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos h1
  set U : ℝ := H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹
  have hU_pos : 0 < U := by positivity
  have h2_18 : ((2 : ℝ) ^ (18 : ℕ)) ≤ H := by norm_num; linarith
  have hlog18 := Real.log_le_log (by positivity) h2_18
  rw [Real.log_pow] at hlog18
  have hlog_ge : (12 : ℝ) ≤ Real.log H := by norm_num at hlog18; linarith [log2_ge_v51]
  have hv_le : (Real.log H)⁻¹ ≤ 1 / 12 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) hlog_ge
  have hv2_le : ((Real.log H) ^ 2)⁻¹ ≤ 1 / 144 := by
    rw [← inv_pow]
    have hv_nn : 0 ≤ (Real.log H)⁻¹ := inv_nonneg.mpr hlog_pos.le
    nlinarith [hv_le]
  have hmult_le : 1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹ ≤ 10 / 9 := by linarith
  have hmult_pos : 0 ≤ 1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹ := by positivity
  have hpart1 : (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) ≤ (1 / 18 : ℝ) * U := by
    have hc := robin_zero_sum_const_le
    calc (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
          (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹))
        ≤ (1 / 20 : ℝ) * (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hU_pos.le hmult_pos)
      _ ≤ (1 / 20 : ℝ) * (U * (10 / 9 : ℝ)) := by gcongr
      _ = (1 / 18 : ℝ) * U := by ring
  have hlog2pi_lt : Real.log (2 * Real.pi) < 2 := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hle : 2 * Real.pi - 1 < 6 := by linarith [Real.pi_lt_d2]
    have hl := Real.log_le_sub_one_of_pos (x := 2 * Real.pi / 4) (by positivity)
    rw [Real.log_div h2pi_pos.ne' (by norm_num)] at hl
    have hl4 : Real.log 4 < 7 / 5 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
      have h2' := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 3
      norm_num [Finset.sum_range_succ] at h2'; linarith
    linarith [Real.pi_lt_d2]
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_d2])
  have hH_inv_le : H⁻¹ ≤ (1 / 500 : ℝ) * H ^ (-(1 / 2 : ℝ)) := by
    have hsq : (500 : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) h0.le).mpr (by norm_num; linarith)
    have hsplit : H⁻¹ = H ^ (-(1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h0.le, ← Real.rpow_neg_one,
          show (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add h0]
    rw [hsplit, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg h0.le _)
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 500) hsq
  have hpart2 : Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) < (1 / 250 : ℝ) * U := by
    have h1' : H⁻¹ * (Real.log H)⁻¹ ≤ (1 / 500 : ℝ) * U := by
      dsimp [U]; calc H⁻¹ * (Real.log H)⁻¹
          ≤ ((1 / 500 : ℝ) * H ^ (-(1 / 2 : ℝ))) * (Real.log H)⁻¹ :=
            mul_le_mul_of_nonneg_right hH_inv_le (inv_nonneg.mpr hlog_pos.le)
        _ = (1 / 500 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by ring
    have h1_pos : 0 < H⁻¹ * (Real.log H)⁻¹ := by positivity
    calc Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)
        < 2 * (H⁻¹ * (Real.log H)⁻¹) := mul_lt_mul_of_pos_right hlog2pi_lt h1_pos
      _ ≤ 2 * ((1 / 500 : ℝ) * U) := mul_le_mul_of_nonneg_left h1' (by norm_num)
      _ = (1 / 250 : ℝ) * U := by ring
  dsimp [U] at hpart1 hpart2 ⊢
  linarith

end V51SchoenfeldConstRob

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro H hH
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 20
  rw [← Real.exp_nat_mul] at hp
  have hlt : Real.exp ((20 : ℕ) * (1 : ℝ)) ≤ Real.exp 30 := Real.exp_le_exp.mpr (by norm_num)
  have h300 : 300000 ≤ H := by
    have h20 : (300000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
    linarith
  have hsc := V51SchoenfeldConstRob.scalar_bound_300k h300
  have h0 : 0 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hU_pos : 0 < H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ := by positivity
  linarith
