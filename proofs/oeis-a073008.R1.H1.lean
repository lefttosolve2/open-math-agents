import OMAReductions.R_oeis_a073008_R1
import Mathlib

open Filter Topology Asymptotics
open MeasureTheory
open OMA.S_oeis_a073008

theorem OMA.solution : OMA.R_oeis_a073008_R1.H1 := by
  intro h2 
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hεM : 1 < ε * M := by rw [div_lt_iff₀ hε] at hM; linarith
  filter_upwards [h2 M] with n hx
  beta_reduce
  have hG : 0 < |(Real.sqrt (n + 1 : ℝ))| := lt_of_le_of_lt (by positivity) hx
  have hG0 : (Real.sqrt (n + 1 : ℝ)) ≠ 0 := abs_pos.mp hG
  rw [Real.dist_eq, show (expectedLength n) / (Real.sqrt (n + 1 : ℝ)) - (proposedValue) = ((expectedLength n) - (proposedValue) * (Real.sqrt (n + 1 : ℝ))) / (Real.sqrt (n + 1 : ℝ)) by
    rw [eq_div_iff hG0, sub_mul, div_mul_cancel₀ _ hG0], abs_div, div_lt_iff₀ hG]
  nlinarith [mul_lt_mul_of_pos_left hx hε,
    mul_nonneg (sub_nonneg.mpr hεM.le) (abs_nonneg ((expectedLength n) - (proposedValue) * (Real.sqrt (n + 1 : ℝ))))]
