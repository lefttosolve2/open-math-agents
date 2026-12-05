import OMAStatements.S_mo_173222
import Mathlib
open CategoryTheory OMA.S_mo_173222

theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C inst R S L F η hlocal huniv adj
  have test (A B : C) (s : A ⟶ B) (X : C) :
      Function.Bijective (fun g : B ⟶ L.obj X => s ≫ g) ↔
        Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g) := by
    constructor
    · intro h
      have k := (adj.homEquiv A X).symm.bijective.comp
        (h.comp (adj.homEquiv B X).bijective)
      simpa only [Function.comp_def, ← adj.homEquiv_naturality_left,
        Equiv.symm_apply_apply] using k
    · intro h
      have k := (adj.homEquiv A X).bijective.comp
        (h.comp (adj.homEquiv B X).symm.bijective)
      simpa only [Function.comp_def, adj.homEquiv_naturality_left,
        Equiv.apply_symm_apply] using k
  constructor
  · intro h A B s hs X hx
    exact (test A B s X).mp (h X hx s hs)
  · intro h X hx A B s hs
    exact (test A B s X).mpr (h s hs X hx)
