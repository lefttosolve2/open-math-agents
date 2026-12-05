import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2
import Mathlib

/-!
Real-analytic threshold for the modulo-3 length parameter.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H1 := by
  intro N s A B hA hB hs0 hsN hF
  let x : ℝ := Real.log (4 * (N : ℝ) / (s : ℝ))
  let F : ℝ := Real.exp (A * x ^ B)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsleN : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hNR : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hsR hsleN
  have hone : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hsR]
    simpa using hsleN
  have harg4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (s : ℝ) := by
    rw [mul_div_assoc]
    calc
      (4 : ℝ) = 4 * 1 := by ring
      _ ≤ 4 * ((N : ℝ) / (s : ℝ)) := mul_le_mul_of_nonneg_left hone (by norm_num)
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_three (by norm_num))
  have hxlog : Real.log 4 ≤ x := by
    dsimp [x]
    exact Real.log_le_log (by norm_num) harg4
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le hlog4 hxlog
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx1
  have hxpow : x ≤ x ^ B := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1.le hB
    simpa using h
  have hxpownn : 0 ≤ x ^ B := Real.rpow_nonneg hx0.le B
  have hE4 : (4 : ℝ) < A * x ^ B := by
    have hscale : 4 * x ^ B ≤ A * x ^ B := mul_le_mul_of_nonneg_right hA hxpownn
    have hbase : (4 : ℝ) < 4 * x ^ B := by nlinarith
    exact lt_of_lt_of_le hbase hscale
  have hFlt : Real.exp 4 < F := by
    dsimp [F]
    exact Real.exp_lt_exp.mpr hE4
  have h48exp : (48 : ℝ) < Real.exp 4 := by
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) he1.le 4
    have hnum : (48 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    exact hnum.trans_le (hpow.trans_eq hexp)
  have hN48R : (48 : ℝ) < (N : ℝ) := by
    have hFN : F ≤ (N : ℝ) := by simpa [F, x] using hF
    exact h48exp.trans (hFlt.trans_le hFN)
  have hN48nat : 48 < N := by exact_mod_cast hN48R
  have hN48 : 48 ≤ N := hN48nat.le
  refine ⟨hN48, ?_⟩
  have hF4 : (4 : ℝ) ≤ F := by linarith
  have hdiv : (N : ℝ) / F ≤ (N : ℝ) / 4 :=
    div_le_div_of_nonneg_left hNR.le (by norm_num) hF4
  have hq : (N : ℝ) / 4 ≤ (((N - 2) / 3 : ℕ) : ℝ) := by
    have h : 3 * N ≤ 12 * ((N - 2) / 3) := by omega
    have hr : 3 * (N : ℝ) ≤ 12 * (((N - 2) / 3 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith
  exact hdiv.trans hq
