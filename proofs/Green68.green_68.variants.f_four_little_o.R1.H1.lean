import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R1
import Mathlib

-- READY step Green68.green_68.variants.f_four_little_o.R1.H1 | PR 114983 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_little_o_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨p₀, hp⟩ := h (k + 1) (by omega)
  refine ⟨p₀, fun p _ hp₀ => ?_⟩
  have h1 := hp p hp₀
  have h1R : ((k : ℝ) + 1) * (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (p : ℝ) ^ 3 := by
    exact_mod_cast h1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp3 : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  have hf : (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (p : ℝ) ^ 3 / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk1]; linarith
  calc (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (p : ℝ) ^ 3 / ((k : ℝ) + 1) := hf
    _ = 1 / ((k : ℝ) + 1) * (p : ℝ) ^ 3 := by ring
    _ ≤ ε * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hk.le hp3
