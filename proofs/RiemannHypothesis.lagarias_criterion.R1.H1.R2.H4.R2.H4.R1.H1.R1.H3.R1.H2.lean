import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

namespace AuxSchoenfeldWin
open Real Finset

private lemma log2_ge_v52 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma log4pi_ge_v52 : (253 / 100 : ℝ) ≤ Real.log (4 * Real.pi) := by
  have qa := Real.sum_range_le_log_div (x := (57 / 257 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at qa
  have qc : (8 : ℝ) * (157 / 100) ≤ 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have qd := Real.log_le_log (by norm_num : (0 : ℝ) < 8 * (157 / 100)) qc
  rw [Real.log_mul (by norm_num) (by norm_num)] at qd
  have qb : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [qb] at qd
  linarith [log2_ge_v52]

set_option maxRecDepth 2048 in
private lemma harm256_le_v52 : (harmonic 256 : ℝ) ≤ (15311 / 2500 : ℝ) := by
  have qb : harmonic 256 ≤ (15311 / 2500 : ℚ) := by decide +kernel
  have qa : (harmonic 256 : ℝ) ≤ ((15311 / 2500 : ℚ) : ℝ) := Rat.cast_mono qb
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at qa
  exact qa

private lemma gamma_two_sub_log_four_pi_le :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ (1 / 20 : ℝ) := by
  have qb := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : ℝ) - Real.log (256 : ℝ) at qb
  have qa : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [qa] at qb
  linarith [harm256_le_v52, log2_ge_v52, log4pi_ge_v52]

lemma scalar_bound_74500 {H : ℝ} (hlo : 74500 ≤ H) :
    (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹ * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) +
      Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) ≤
      (13 / 200 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) := by
  have h0 : 0 < H := by linarith
  have h1 : 1 < H := by linarith
  have hlog_pos : 0 < Real.log H := Real.log_pos h1
  set U : ℝ := H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹
  have hU_pos : 0 < U := by positivity
  have h2_16 : ((2 : ℝ) ^ (16 : ℕ)) ≤ H := by norm_num; linarith
  have hlog_ge : (11 : ℝ) ≤ Real.log H := by
    have hl := Real.log_le_log (by positivity) h2_16
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [log2_ge_v52]
  have hv_le : (Real.log H)⁻¹ ≤ 1 / 11 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 11) hlog_ge
    simpa [one_div] using h
  have hv2_le : ((Real.log H) ^ 2)⁻¹ ≤ 1 / 121 := by
    rw [← inv_pow]
    have hnn : 0 ≤ (Real.log H)⁻¹ := by positivity
    nlinarith
  have hbrack : 1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹ ≤ 137 / 121 := by
    linarith
  have hc_le := gamma_two_sub_log_four_pi_le
  have hterm1 : (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) ≤ (137 / 2420 : ℝ) * U := by
    have hbr_pos : 0 ≤ 1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹ := by positivity
    calc (eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
            (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹))
        ≤ (1 / 20 : ℝ) * (U * (1 + (Real.log H)⁻¹ + 4 * ((Real.log H) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_right hc_le (mul_nonneg hU_pos.le hbr_pos)
      _ ≤ (1 / 20 : ℝ) * (U * (137 / 121 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbrack hU_pos.le) (by norm_num)
      _ = (137 / 2420 : ℝ) * U := by ring
  have h2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h2pi : 2 * Real.pi ≤ (2.71828 : ℝ) ^ (2 : ℕ) := by norm_num; linarith
    have he : (2.71828 : ℝ) ^ (2 : ℕ) ≤ (Real.exp 1) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    rw [Real.log_le_iff_le_exp (by positivity)]
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hsqrt_ge : (272 : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) h0.le).mpr (by norm_num; linarith)
  have hH_inv : H⁻¹ ≤ (1 / 272 : ℝ) * H ^ (-(1 / 2 : ℝ)) := by
    have hsplit : H⁻¹ = H ^ (-(1 / 2 : ℝ)) * (H ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h0.le, ← Real.rpow_neg_one,
          show (-1 : ℝ) = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add h0]
    rw [hsplit]
    have hi : (H ^ (1 / 2 : ℝ))⁻¹ ≤ 1 / 272 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 272) hsqrt_ge
      simpa [one_div] using h
    have hp : 0 ≤ H ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  have hterm2 : Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹) ≤ (1 / 136 : ℝ) * U := by
    have h1_nn : 0 ≤ H⁻¹ * (Real.log H)⁻¹ := by positivity
    calc Real.log (2 * Real.pi) * (H⁻¹ * (Real.log H)⁻¹)
        ≤ 2 * (H⁻¹ * (Real.log H)⁻¹) := mul_le_mul_of_nonneg_right h2pi_le h1_nn
      _ ≤ 2 * (((1 / 272 : ℝ) * H ^ (-(1 / 2 : ℝ))) * (Real.log H)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_inv (inv_nonneg.mpr hlog_pos.le)) (by norm_num)
      _ = (1 / 136 : ℝ) * U := by dsimp [U]; ring
  dsimp [U] at hterm1 hterm2 ⊢
  linarith

end AuxSchoenfeldWin

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H1_R1_H3_R1.H2 := by
  intro H hlo _
  exact AuxSchoenfeldWin.scalar_bound_74500 hlo
