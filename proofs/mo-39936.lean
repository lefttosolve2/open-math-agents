import OMAStatements.S_mo_39936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, fun e' he' => ?_⟩
  haveI := p.epi
  exact CategoryTheory.Iso.ext ((CategoryTheory.cancel_epi p.quotient).1 (he'.trans he.symm))
