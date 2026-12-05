import OMAStatements.S_mo_429191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  -- a sieve is determined by its set of arrows, a subset of the small type `Σ Y, (Y ⟶ X)`
  refine small_of_injective
    (f := fun S : CategoryTheory.Sieve X =>
      {p : Σ Y : C, (Y ⟶ X) | S.arrows p.2}) ?_
  intro S T h
  apply CategoryTheory.Sieve.arrows_ext
  funext Y f
  have h1 := Set.ext_iff.1 h ⟨Y, f⟩
  exact propext h1
