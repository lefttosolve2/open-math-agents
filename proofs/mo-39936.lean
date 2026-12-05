import OMAStatements.S_mo_39936
import Mathlib

/-!
An isomorphism compatible with the two quotient maps exists by hypothesis. It is unique because
the first quotient map is an epimorphism: two such isomorphisms have the same underlying morphism
after composing with it, hence are equal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  have hepi : CategoryTheory.Epi p.quotient := p.epi
  refine ⟨e, he, fun e' he' => ?_⟩
  apply CategoryTheory.Iso.ext
  exact (CategoryTheory.cancel_epi p.quotient).mp (he'.trans he.symm)
