import OMAReductions.R_oeis_a355187_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  unfold OMA.R_oeis_a355187_R1.H1
  intro h 
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |16 * x - 15 * y| < 16 * y → |x / y - 15 / 16| < ε := by
    intro x y hxy
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (16 * x - 15 * y))
      linarith
    have e : x / y - 15 / 16 = (16 * x - 15 * y) / (16 * y) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * y), div_lt_iff₀ (by positivity)]
    have h3 : |16 * x - 15 * y| < 1 / ((k : ℝ) + 1) * (16 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) |16 * x - 15 * y|]
    calc |16 * x - 15 * y| < 1 / ((k : ℝ) + 1) * (16 * y) := h3
      _ < ε * (16 * y) := mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨N₀, hN⟩ := h  k
  refine ⟨N₀, fun n hv => ?_⟩
  rw [Real.dist_eq]
  apply gen
  have := hN n hv
  exact_mod_cast this
