import Mathlib

universe u

open CategoryTheory
open CategoryTheory.Limits

namespace OMA.S_mo_169152

theorem main : ∀ {C : Type u} [Category C]
    {A B Cobj X P : C}
    (f : A ⟶ Cobj) (g : B ⟶ Cobj)
    (xA : X ⟶ A) (xB : X ⟶ B)
    (pA : P ⟶ A) (pB : P ⟶ B),
    IsPullback xA xB f g →
    IsPullback pA pB f g →
    ∀ (σ : X ⟶ P) (χ : P ⟶ X),
    σ ≫ pA = xA → σ ≫ pB = xB →
    χ ≫ xA = pA → χ ≫ xB = pB →
    ∃ i : X ≅ P, i.hom = σ ∧ i.inv = χ := by sorry

end OMA.S_mo_169152
