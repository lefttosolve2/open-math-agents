import Mathlib

/-! A fully faithful right adjoint can preserve weak equivalences,
fibrations, and cofibrations, while its left Quillen adjoint sends a
cofibrant replacement to a map that is not a weak equivalence.

Source: https://mathoverflow.net/questions/427730
-/

namespace OMA.S_mo_427730

open CategoryTheory HomotopicalAlgebra Limits

theorem main :
    ∀ (C D : Type) [Category.{0} C] [Category.{0} D] [ModelCategory C] [ModelCategory D]
      (L : C ⥤ D) (R : D ⥤ C),
      Nonempty (L ⊣ R) → R.Full → R.Faithful →
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (R.map f)) →
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), Fibration f → Fibration (R.map f)) →
      (∀ ⦃X Y : D⦄ (f : X ⟶ Y), Cofibration f → Cofibration (R.map f)) →
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → Cofibration (L.map f)) →
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Cofibration f → WeakEquivalence f →
        Cofibration (L.map f) ∧ WeakEquivalence (L.map f)) →
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsCofibrant X → Fibration f →
        WeakEquivalence f → WeakEquivalence (L.map f) ∧ Fibration (L.map f) := by sorry

end OMA.S_mo_427730
