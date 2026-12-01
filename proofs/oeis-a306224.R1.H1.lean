import OMAReductions.R_oeis_a306224_R1
import Mathlib

open OMA.S_oeis_a306224

theorem OMA.solution : OMA.R_oeis_a306224_R1.H1 := by
  intro hcore
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) :=
      div_nonneg (Real.log_natCast_nonneg _) hlogn
    linarith
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / b)
    have hkR : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk0 : 0 < k := by exact_mod_cast hkR
    have hbk : (1 : ℝ) < b * k := by
      rw [div_lt_iff₀ hb] at hk; linarith
    filter_upwards [hcore k hk0, Filter.eventually_ge_atTop 2] with n hn hn2
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    rw [div_lt_iff₀ hlogn]
    rcases Nat.eq_zero_or_pos (a n) with h0 | hpos
    · rw [h0]; simp; positivity
    · have hR : ((a n : ℕ) : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn
      have hapos : (0 : ℝ) < a n := by exact_mod_cast hpos
      have hl := Real.log_le_log (by positivity) hR
      rw [Real.log_pow] at hl
      have hla : 0 ≤ Real.log (a n : ℝ) := Real.log_natCast_nonneg _
      nlinarith
