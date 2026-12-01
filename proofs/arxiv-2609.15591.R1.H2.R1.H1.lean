import OMAReductions.R_arxiv_2609_15591_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R1.H1 := by
  intro h2 d hd V _ _ G _ hRam hCol
  obtain ⟨σ, hσ, hν⟩ := h2 d hd V G hRam hCol
  refine ⟨σ, hσ, fun μ hμ => ?_⟩
  have hsq_le : μ ^ 2 ≤ 4 * ((d : ℝ) - 1) :=
    hν (μ ^ 2) (Module.End.HasUnifEigenvalue.pow hμ 2)
  have hd_nn : 0 ≤ (d : ℝ) - 1 := by
    have hd_r : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by positivity
  have hsq_rhs : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 = 4 * ((d : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt hd_nn]
    ring
  rw [← hsq_rhs] at hsq_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hrhs_nn)
