import Mathlib

/-!
# Zigzags of weak equivalences detect isomorphisms in the localization
Source: https://mathoverflow.net/questions/337098

The asker wants conditions on a category with weak equivalences `(C, W)` guaranteeing that two objects
that are isomorphic in the localization `C[W^{-1}]` are connected by a zigzag of weak equivalences.
He notes that 2-out-of-6 alone is not enough, and proposes saturation of `W` as a candidate.

Claim below (Gabriel-Zisman calculus of fractions): if `W` admits a left calculus of fractions and is
saturated (every morphism inverted by the localization functor `L` lies in `W`), then any two objects
`X`, `Y` with `L X ≅ L Y` are joined by a cospan of weak equivalences `X ⟶ Z ⟵ Y`, a zigzag of length two.
Here `L : C ⥤ D` is an arbitrary localization functor of `C` at `W`.
-/

namespace OMA.S_mo_337098

open CategoryTheory

theorem main : ∀ {C : Type*} [Category C] {D : Type*} [Category D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] [W.HasLeftCalculusOfFractions],
    (∀ {A B : C} (f : A ⟶ B), IsIso (L.map f) → W f) →
    ∀ (X Y : C), Nonempty (L.obj X ≅ L.obj Y) →
      ∃ (Z : C) (a : X ⟶ Z) (b : Y ⟶ Z), W a ∧ W b := by
  sorry

end OMA.S_mo_337098
