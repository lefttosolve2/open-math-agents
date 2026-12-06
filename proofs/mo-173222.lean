import OMAStatements.S_mo_173222
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_173222.main := by
  intro C _ R S L F η _ _ adj
  have key : ∀ {A B : C} (s : A ⟶ B) (X : C),
      Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g) ↔
        Function.Bijective (fun g : B ⟶ L.obj X => s ≫ g) := by
    intro A B s X
    have hcomm : (fun g : B ⟶ L.obj X => s ≫ g) ∘ (adj.homEquiv B X)
        = (adj.homEquiv A X) ∘ (fun g : F.obj B ⟶ X => F.map s ≫ g) := by
      funext g
      simp [Adjunction.homEquiv_naturality_left]
    constructor
    · intro h
      have e : (fun g : B ⟶ L.obj X => s ≫ g)
          = (adj.homEquiv A X) ∘ (fun g : F.obj B ⟶ X => F.map s ≫ g) ∘ (adj.homEquiv B X).symm := by
        rw [← Function.comp_assoc, ← hcomm]
        funext g
        simp
      rw [e]
      exact (adj.homEquiv A X).bijective.comp (h.comp (adj.homEquiv B X).symm.bijective)
    · intro h
      have e : (fun g : F.obj B ⟶ X => F.map s ≫ g)
          = (adj.homEquiv A X).symm ∘ (fun g : B ⟶ L.obj X => s ≫ g) ∘ (adj.homEquiv B X) := by
        rw [hcomm]
        funext g
        simp
      rw [e]
      exact (adj.homEquiv A X).symm.bijective.comp (h.comp (adj.homEquiv B X).bijective)
  constructor
  · intro h A B s hs X hX
    exact (key s X).2 (h X hX s hs)
  · intro h X hX A B s hs
    exact (key s X).1 (h s hs X hX)
