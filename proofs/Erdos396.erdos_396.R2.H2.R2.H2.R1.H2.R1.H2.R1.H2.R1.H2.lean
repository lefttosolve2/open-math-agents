import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Filter Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A hA
  apply eventually_atTop.1
  have h₁ := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have h₂ := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((A : ℝ) * (Real.log 4 + 1))
  filter_upwards [h₁, h₂, eventually_ge_atTop 2] with X hx hlog hX
  simp only [Nat.floor_natCast] at hx
  change (A : ℝ) * (Real.log 4 + 1) ≤ Real.log (X : ℝ) at hlog
  have hp : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hx' := (le_div_iff₀ hp).1 hx
  have hfinal : (A : ℝ) * (Nat.primeCounting X : ℝ) ≤ (X : ℝ) := by
    apply (mul_le_mul_iff_left₀ hp).1
    calc
      _ = (A : ℝ) * ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ)) := mul_le_mul_of_nonneg_left hx' (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ X by positivity)]
  rw [← Nat.count_eq_card_filter_range]
  exact (Nat.mul_le_mul_left A (Nat.monotone_primeCounting' (Nat.le_succ X))).trans (by exact_mod_cast hfinal)
