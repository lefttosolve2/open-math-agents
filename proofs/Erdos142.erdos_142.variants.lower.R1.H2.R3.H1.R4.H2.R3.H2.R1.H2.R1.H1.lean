import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# N / exp(A log(4N/|S|)^B) ≤ ⌊(N - 1)/2⌋

Step H1 of reduction R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1 of Erdős 142 (reduction by @muhuuh): for N ≥
4, nonempty S ⊆ [1, N] and A, B ≥ 1: N / exp(A log(4N/|S|)^B) ≤ ⌊(N - 1)/2⌋. Elementary.

Proof. |S| ≤ N gives L = log(4N/|S|) ≥ log 4 ≥ 1, so A L^B ≥ L ≥ log 4 and the exponential is at
least 4; and N/4 ≤ ⌊(N - 1)/2⌋ for N ≥ 4.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1.H1 := by
  intro N S A B hA hB hS hpos hN
  have hcard : S.card ≤ N := by
    have h := Finset.card_le_card hS
    simpa using h
  have hSR : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcR : (S.card : ℝ) ≤ N := by exact_mod_cast hcard
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSR]
    nlinarith
  have hl4 : (1 : ℝ) ≤ Real.log 4 := by
    have h6 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (4 * (N : ℝ) / (S.card : ℝ)) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : Real.log 4 ≤ L := by
    rw [hLdef]
    exact Real.log_le_log (by norm_num) h4
  have hL1 : 1 ≤ L := le_trans hl4 hL
  have hpow : L ≤ L ^ B := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 hB
    rwa [Real.rpow_one] at h
  have hexp : (4 : ℝ) ≤ Real.exp (A * L ^ B) := by
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (A * L ^ B) := Real.exp_le_exp.mpr (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hA) (le_trans (le_trans zero_le_one hL1) hpow)])
  have hdiv : (N : ℝ) / Real.exp (A * L ^ B) ≤ (N : ℝ) / 4 :=
    div_le_div_of_nonneg_left hNR.le (by norm_num) hexp
  have hfl : (N : ℝ) / 4 ≤ (((N - 1) / 2 : ℕ) : ℝ) := by
    have h2 : N ≤ 4 * ((N - 1) / 2) := by omega
    have h3 : (N : ℝ) ≤ 4 * (((N - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  exact hdiv.trans hfl
