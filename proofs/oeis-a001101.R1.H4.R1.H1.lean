import OMAReductions.R_oeis_a001101_R1_H4_R1

open Filter OMA.S_oeis_a001101
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a001101_R1_H4_R1.H1 := by
  rintro ⟨k, N, hk1, hN⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2) ^ 2 / (k : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left N 1) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right N 1) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hpow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog_le : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hsq : ((Nat.log 2 x : ℝ) * Real.log 2) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (Nat.log 2 x : ℝ) * Real.log 2 := by positivity
    nlinarith
  have hbound : (x : ℝ) ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) * (Nat.log 2 x : ℝ) ^ 2 := by
    exact_mod_cast hN x hxN
  have hmul : (x : ℝ) * (Real.log 2) ^ 2 ≤
      (k : ℝ) * (Nat.count IsMoran x : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) := by positivity
    have hstep1 : (x : ℝ) * (Real.log 2) ^ 2 ≤
        (k : ℝ) * (Nat.count IsMoran x : ℝ) * ((Nat.log 2 x : ℝ) * Real.log 2) ^ 2 := by
      have : (k : ℝ) * (Nat.count IsMoran x : ℝ) * ((Nat.log 2 x : ℝ) * Real.log 2) ^ 2 =
          ((k : ℝ) * (Nat.count IsMoran x : ℝ) * (Nat.log 2 x : ℝ) ^ 2) * (Real.log 2) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hbound (by positivity)
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsq hnn)
  rw [div_le_div_iff₀ hk_pos hx_pos]
  linarith
