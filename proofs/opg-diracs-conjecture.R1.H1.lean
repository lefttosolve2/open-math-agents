import OMAReductions.R_opg_diracs_conjecture_R1
import Mathlib



theorem OMA.solution : OMA.R_opg_diracs_conjecture_R1.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ) / 2, fun P hP => ?_⟩
  obtain ⟨p, hp, hle⟩ := h P hP
  refine ⟨p, hp, ?_⟩
  have hR : (P.card : ℝ) ≤ 2 * (OMA.S_opg_diracs_conjecture.linesThrough P p : ℝ) + (C : ℝ) := by
    exact_mod_cast hle
  linarith
