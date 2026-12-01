import OMAReductions.R_oeis_a261580_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a261580_R1.H1 := by
  unfold OMA.R_oeis_a261580_R1.H1
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |24 * x - 7 * y| < 24 * y → |x / y - 7 / 24| < ε := by
    intro x y hxy
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (24 * x - 7 * y))
      linarith
    have e : x / y - 7 / 24 = (24 * x - 7 * y) / (24 * y) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * y), div_lt_iff₀ (by positivity)]
    have h3 : |24 * x - 7 * y| < 1 / ((k : ℝ) + 1) * (24 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) |24 * x - 7 * y|]
    calc |24 * x - 7 * y| < 1 / ((k : ℝ) + 1) * (24 * y) := h3
      _ < ε * (24 * y) := mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hv => ?_⟩
  rw [Real.dist_eq]
  apply gen
  have := hN x hv
  exact_mod_cast this
