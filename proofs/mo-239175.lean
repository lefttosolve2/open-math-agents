import OMAStatements.S_mo_239175
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have := congrArg (fun p : ℕ[X] => p.eval 2) h
  simp at this
