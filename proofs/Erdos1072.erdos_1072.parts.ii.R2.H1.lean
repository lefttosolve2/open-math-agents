import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2
import Mathlib

open Nat Filter Finset Set
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H1 := by
  rintro ⟨P, hP, hd, h⟩
  refine ⟨P, hP, hd, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (m + 1)] with p hp
  have hR : ((m : ℝ) + 1) * (Erdos1072.f p : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (Erdos1072.f p : ℝ) / (p : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hle hm
