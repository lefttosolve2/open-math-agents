import OMAReductions.R_Erdos200_erdos_200_R2
import Mathlib

-- READY step Erdos200.erdos_200.R2.H1 | PR 114699 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h (2 * (⌈1 / c⌉₊ + 1)) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hb := hN n (le_of_max_le_left hn)
  set L := Erdos200.longestPrimeArithmeticProgressions n
  set C := ⌈1 / c⌉₊
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog0]
  have hbR : ((2 : ℝ)) ^ (2 * (C + 1) * L) ≤ (n : ℝ) := by exact_mod_cast hb
  have hlog : ((2 * (C + 1) * L : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hbR
  push_cast at hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2' : (0 : ℝ) < Real.log 2 := by linarith
  have h1 : 1 / c ≤ (C : ℝ) := Nat.le_ceil _
  have hcm : 1 ≤ c * ((C : ℝ) + 1) := by
    rw [div_le_iff₀ hc] at h1; nlinarith
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have e1 : c * (2 * ((C : ℝ) + 1) * L * Real.log 2) ≤ c * Real.log n :=
    mul_le_mul_of_nonneg_left hlog hc.le
  have hX : (0 : ℝ) ≤ 2 * L * Real.log 2 := by positivity
  have e2 : 2 * L * Real.log 2 ≤ c * (2 * ((C : ℝ) + 1) * L * Real.log 2) := by
    have := mul_le_mul_of_nonneg_right hcm hX
    linarith [this]
  have e3 : (L : ℝ) ≤ 2 * L * Real.log 2 := by nlinarith
  linarith
