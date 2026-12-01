import OMAReductions.R_oeis_a378568_R1
import Mathlib

/-!
# Proof of `oeis-a378568.R1.H1`

Bridge: `Nat.log 2 n ≤ logb 2 n = log n / log 2 ≤ 2 log n` because `log 2 > 1/2`, so
`a n ≤ C · Nat.log 2 n` eventually gives `|a n| ≤ 2C · |log n|` eventually.
-/

open OMA.S_oeis_a378568 in
theorem OMA.solution : OMA.R_oeis_a378568_R1.H1 := by
  rintro ⟨C, hC⟩
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [hC] with n hn
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have key : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h := Real.natLog_le_logb n 2
    rw [Real.logb] at h
    push_cast at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc : ((a n : ℕ) : ℝ) ≤ ((C * Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast at hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hl]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left key hC0]
