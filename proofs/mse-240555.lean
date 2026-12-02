import OMAStatements.S_mse_240555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_240555.main := by
  intro R _ h
  exact isNoetherianRing_of_surjective (Polynomial R) R Polynomial.constantCoeff (fun r => ⟨Polynomial.C r, by simp⟩)
