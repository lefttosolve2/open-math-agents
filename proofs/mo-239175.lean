import OMAStatements.S_mo_239175
import Mathlib

open OMA.S_mo_239175 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have h4 := congr_arg (fun p : ℕ[X] => p.coeff 4) h
  simp [Polynomial.coeff_X_pow] at h4
