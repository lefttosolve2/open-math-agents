import OMAReductions.R_Erdos1035_erdos_1035_R2
import Mathlib

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1035_erdos_1035_R2.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  intro n G _ hdeg
  apply hm n G
  intro v
  have h := hdeg v
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e : (1 - 1 / ((m : ℝ) + 1)) * (2 : ℝ) ^ n = (m : ℝ) * 2 ^ n / ((m : ℝ) + 1) := by
    field_simp <;> ring
  rw [e, gt_iff_lt, div_lt_iff₀ hm1] at h
  have : (m : ℝ) * 2 ^ n < ((m : ℝ) + 1) * (G.degree v : ℝ) := by linarith
  exact_mod_cast this
