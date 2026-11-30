import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
import Mathlib

-- READY step CramerConjecture.cramer_conjecture.R2.H1 | PR 116933 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, hC⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h := hC n hn
  set a := Nat.nth Nat.Prime n with ha
  have hL : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log a := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · simp [h0]
    · rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hpos.ne')
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogn : 0 ≤ Real.log a := Real.log_natCast_nonneg a
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hR : (primeGap n : ℝ) ≤ C * (Nat.log 2 a : ℝ) ^ 2 := by exact_mod_cast h
  have hL0 : (0 : ℝ) ≤ Nat.log 2 a := by positivity
  have hL2 : (Nat.log 2 a : ℝ) ≤ 2 * Real.log a := by nlinarith
  have hsq : (Nat.log 2 a : ℝ) ^ 2 ≤ 4 * Real.log a ^ 2 := by nlinarith
  have hC0 : (0 : ℝ) ≤ C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hC0]
