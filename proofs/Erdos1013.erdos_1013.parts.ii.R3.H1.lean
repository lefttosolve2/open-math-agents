import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  unfold OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |1 * x - 1 * y| < 1 * y → |x / y - 1 / 1| < ε := by
    intro x y hxy
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (1 * x - 1 * y))
      linarith
    have e : x / y - 1 / 1 = (1 * x - 1 * y) / (1 * y) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 * y), div_lt_iff₀ (by positivity)]
    have h3 : |1 * x - 1 * y| < 1 / ((k : ℝ) + 1) * (1 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) |1 * x - 1 * y|]
    calc |1 * x - 1 * y| < 1 / ((k : ℝ) + 1) * (1 * y) := h3
      _ < ε * (1 * y) := mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq]
  have hg := gen (Erdos1013.h3 (j + 1) : ℝ) (Erdos1013.h3 j : ℝ) (by exact_mod_cast hN j hj)
  simpa using hg
