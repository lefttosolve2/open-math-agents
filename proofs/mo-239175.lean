import OMAStatements.S_mo_239175
import Mathlib

open OMA.S_mo_239175
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have := congrArg (fun p : ℕ[X] => p.coeff 4) h
  simp [coeff_X_pow, coeff_one, coeff_X] at this
