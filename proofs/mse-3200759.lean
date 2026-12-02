import OMAStatements.S_mse_3200759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3200759.main := by
  intro R _ h
  have hs : Function.Surjective (LaurentPolynomial.eval₂ (RingHom.id R) 1) := by
    intro r
    exact ⟨LaurentPolynomial.C r, by simp⟩
  haveI := isNoetherianRing_of_surjective _ _ _ hs
  infer_instance
