import OMAReductions.R_oeis_a038667_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a038667_R1.H1 := by
  unfold OMA.R_oeis_a038667_R1.H1
  intro h ε hε N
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
  obtain ⟨n, hn, hn2, hb⟩ := h k N
  refine ⟨n, hn, hn2, ?_⟩
  have hg := gen (OMA.S_oeis_a038667.b n : ℝ) (OMA.S_oeis_a038667.a n : ℝ) (by exact_mod_cast hb)
  simpa using hg
