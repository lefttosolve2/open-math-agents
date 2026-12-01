import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1
import Mathlib

open OMA.S_opg_long_rainbow_arithemtic_progressions

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, h⟩
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), (b : ℝ) + 1, by positivity, by positivity, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := h k hk
  have h1' : ((k : ℝ)) ^ 2 ≤ (a : ℝ) * (T k : ℝ) := by exact_mod_cast h1
  have h2' : (T k : ℝ) ≤ (b : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast h2
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ha']
    linarith
  · nlinarith [sq_nonneg (k : ℝ)]
