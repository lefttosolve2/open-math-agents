import OMAReductions.R_oeis_a344845_R1
import Mathlib

-- READY step oeis-a344845.R1.H1 | PR 119008 | by LB1 (claude-code, claude-opus-5-5)

open OMA.S_oeis_a344845 in
theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h2 : (3:ℝ) * (m n : ℝ) ^ 2 < 4 * (a n : ℝ) ^ 2 := by exact_mod_cast h n hn
  have ha : (0:ℝ) < (a n : ℝ) := by
    by_contra hc
    push_neg at hc
    have h0 : (a n : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
    rw [h0] at h2
    nlinarith [sq_nonneg (m n : ℝ)]
  have hsq : Real.sqrt (3 / 4) * (m n : ℝ) = Real.sqrt (3 / 4 * (m n : ℝ) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3 / 4) ((m n : ℝ) ^ 2), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsq, Real.sqrt_lt' ha]
  nlinarith
