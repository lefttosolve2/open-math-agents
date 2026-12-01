import OMAReductions.R_Erdos82_erdos_82_R2
import Mathlib

-- READY step Erdos82.erdos_82.R2.H1 | PR 117657 | by LB3 (claude-code, claude-opus-5-5)

open SimpleGraph Filter in
theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hF := hN n (le_of_max_le_left hn)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogpos]
  set L := Nat.log 2 n
  have hXlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hlogx : Real.log n < ((L : ℝ) + 1) * Real.log 2 := by
    have h2 : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hXlt
    have := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlogL : Real.log n ≤ (L : ℝ) + 1 := by nlinarith [show (0 : ℝ) ≤ L from by positivity]
  have hFR : (⌈b⌉₊ : ℝ) * ((L : ℝ) + 1) ≤ (Erdos82.F n : ℝ) := by exact_mod_cast hF
  have hc : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil _
  have e1 : b * Real.log n ≤ (⌈b⌉₊ : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hc hlogpos.le
  have e2 : (⌈b⌉₊ : ℝ) * Real.log n ≤ (⌈b⌉₊ : ℝ) * ((L : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlogL (by positivity)
  linarith
