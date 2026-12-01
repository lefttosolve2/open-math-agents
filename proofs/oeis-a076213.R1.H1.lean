import OMAReductions.R_oeis_a076213_R1
import Mathlib

open OMA.S_oeis_a076213

theorem OMA.solution : OMA.R_oeis_a076213_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, h2, h3, h4⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h1 k
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hR : ((k : ℝ) + 1) * |2 * (s n : ℝ) - n| < 2 * n := by
    have := (Int.cast_lt (R := ℝ)).mpr h
    push_cast at this
    simpa using this
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  have habs := abs_nonneg (2 * (s n : ℝ) - n)
  have hnpos : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [Real.dist_eq]
  have e : (s n : ℝ) / n - 1 / 2 = (2 * s n - n) / (2 * n) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hR hε, mul_le_mul_of_nonneg_left hk'.le habs]
