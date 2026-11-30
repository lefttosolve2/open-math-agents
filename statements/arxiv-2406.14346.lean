import Mathlib

/-!
# Simultaneous amalgamation of a parallel pair

Jérémie Marquès, *Atomic Toposes with Co-Well-Founded Categories of Atoms*, Lemma 7.
https://arxiv.org/abs/2406.14346

In a small category with amalgamation, two arrows out of the same object can
be extended across a given arrow using a single common map out of their codomain.
The left Ore condition is written directly as existence of cocones over spans.
-/

namespace OMA.S_arxiv_2406_14346

open CategoryTheory

def HasAmalgamation (C : Type*) [SmallCategory C] : Prop :=
  ∀ {A B X : C} (f : A ⟶ B) (g : A ⟶ X),
    ∃ (Y : C) (u : B ⟶ Y) (v : X ⟶ Y), f ≫ u = g ≫ v

theorem main : ∀ (C : Type*) [SmallCategory C] (_ : HasAmalgamation C)
    {A B X : C} (f : A ⟶ B) (α β : A ⟶ X),
    ∃ (Y : C) (g : X ⟶ Y) (α' β' : B ⟶ Y),
      α ≫ g = f ≫ α' ∧ β ≫ g = f ≫ β' := by
  sorry

end OMA.S_arxiv_2406_14346
