import OMAStatements.S_mse_2410940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2410940.main := by
  intro R _ f n h
  obtain ⟨q, hq⟩ := h
  have h1 := congrArg (Polynomial.eval 1) hq
  simp at h1
  have h2 : Polynomial.X - Polynomial.C 1 ∣ f := Polynomial.dvd_iff_isRoot.mpr h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨g.comp (Polynomial.X ^ n), ?_⟩
  rw [hg, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_one]
