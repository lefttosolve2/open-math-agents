import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H2 := by
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 10000, eventually_ge_atTop 1] with N hL hN1
  intro s N' h2s hN
  set L := Real.log (N : ℝ) with hLdef
  have hL0 : (0 : ℝ) < L := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  -- s log 2 ≤ 2 log L
  have hlogL0 : 0 < Real.log L := Real.log_pos (by linarith)
  have h1 : (s : ℝ) * Real.log 2 ≤ 2 * Real.log L := by
    have := Real.log_le_log (by positivity) h2s
    rwa [Real.log_pow, Real.log_pow] at this
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hs : (s : ℝ) ≤ 3 * Real.log L := by nlinarith
  -- floor power
  have hfl : ((⌊L⌋₊ : ℕ) : ℝ) ≤ L := Nat.floor_le hL0.le
  have hpow : ((⌊L⌋₊ : ℕ) : ℝ) ^ s ≤ L ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl s
  have hN'0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have hN2 : (N : ℝ) ≤ L ^ s * N' := hN.trans (mul_le_mul_of_nonneg_right hpow hN'0)
  have hN'pos : (0 : ℝ) < N' := by
    rcases hN'0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hN2
      linarith
  have hlogN : L ≤ s * Real.log L + Real.log (N' : ℝ) := by
    have := Real.log_le_log hNpos hN2
    rwa [Real.log_mul (by positivity) hN'pos.ne', Real.log_pow] at this
  -- (log L)^2 is small
  set q := L ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hL0.le _
  have hq4 : q ^ 4 = L := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hq10 : 10 ≤ q := by
    by_contra hcon
    push_neg at hcon
    have : q ^ 4 < 10 ^ 4 := pow_lt_pow_left₀ hcon hq0 (by norm_num)
    rw [hq4] at this
    linarith
  have hlogq : Real.log L ≤ 4 * q := by
    have h3 : Real.log L ≤ q / (1 / 4) := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 4)
    have e : q / (1 / 4) = 4 * q := by ring
    linarith
  have hsq : 3 * Real.log L ^ 2 ≤ L / 2 := by
    have a1 : Real.log L ^ 2 ≤ (4 * q) ^ 2 := pow_le_pow_left₀ hlogL0.le hlogq 2
    have a1' : Real.log L ^ 2 ≤ 16 * q ^ 2 := by
      have : (4 * q) ^ 2 = 16 * q ^ 2 := by ring
      linarith
    have a3 : (100 : ℝ) ≤ q ^ 2 := by nlinarith
    have hL' : L = q ^ 2 * q ^ 2 := by rw [← hq4]; ring
    have a4 : 48 * q ^ 2 ≤ q ^ 2 * q ^ 2 / 2 := by nlinarith [sq_nonneg q]
    linarith
  have hs2 : (s : ℝ) * Real.log L ≤ 3 * Real.log L ^ 2 := by
    have := mul_le_mul_of_nonneg_right hs hlogL0.le
    nlinarith
  linarith
