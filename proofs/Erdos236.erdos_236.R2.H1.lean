import OMAReductions.R_Erdos236_erdos_236_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos236_erdos_236_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  obtain ⟨N, hN⟩ := h (2 * (m + 1))
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have key := hN n hnN
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hc : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hc
  have hl2 := Real.log_two_gt_d9
  have hkey : ((2 * (m + 1) : ℕ) : ℝ) * (Erdos236.f n : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at hkey
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by positivity
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hf0 : (0 : ℝ) ≤ (Erdos236.f n : ℝ) := by positivity
  have hcm : 1 < c * ((m : ℝ) + 1) := by
    have : 1 / c < (m : ℝ) := hm
    rw [div_lt_iff₀ hc] at this
    nlinarith
  rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hlogn]
  have h1 : ((m : ℝ) + 1) * (Erdos236.f n : ℝ) ≤ Real.log n := by nlinarith
  nlinarith
