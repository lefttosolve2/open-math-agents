import Mathlib

/-!
# Kan extensions and orthogonality

Source: https://mathoverflow.net/questions/290917

Formalized fragment, at the level of `Cat`. Take functors `f : A ⥤ B`, `g : A ⥤ C`,
`h : C ⥤ B` and a 2-cell `η : f ⟶ g ⋙ h`. Then `(h, η)` is a left Kan extension of `f`
along `g` if and only if, for every `k : C ⥤ B`, the map `β ↦ η ≫ (g ◁ β)` is a bijection
`Nat(h, k) ≃ Nat(f, g ⋙ k)`.

This is the "weak lifting" property the question describes. Unlike an orthogonality
condition, it does not require the unit `η` to be an identity or an isomorphism.
-/

namespace OMA.S_mo_290917

open CategoryTheory

theorem main : ∀ {A B C : Type} [Category A] [Category B] [Category C]
    (f : A ⥤ B) (g : A ⥤ C) (h : C ⥤ B) (η : f ⟶ g ⋙ h),
    h.IsLeftKanExtension η ↔
      ∀ k : C ⥤ B, Function.Bijective (fun β : h ⟶ k => η ≫ Functor.whiskerLeft g β) := by sorry

end OMA.S_mo_290917
