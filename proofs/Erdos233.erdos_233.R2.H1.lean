import OMAReductions.R_Erdos233_erdos_233_R2
import Mathlib

-- READY step Erdos233.erdos_233.R2.H1 | PR 117305 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  have h := hC N hN
  have hL : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne')
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hR : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤ C * N * (Nat.log 2 N : ℝ) ^ 2 := by
    exact_mod_cast h
  push_cast at hR
  have hL0 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
  have hL2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by nlinarith
  have hsq : (Nat.log 2 N : ℝ) ^ 2 ≤ 4 * Real.log N ^ 2 := by nlinarith
  have hC0 : (0 : ℝ) ≤ (C : ℝ) * N := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hC0]
