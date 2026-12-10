import Mathlib

/-!
# Adjunctions between skeletal categories
Source: https://mathoverflow.net/questions/498332
The asker wants to know what an adjunction `L ⊣ R` looks like when both categories are skeletal.
Precise claim: if `C` and `D` are skeletal and `R` is fully faithful (a reflective situation), then the
adjunction is rigid on objects: `L (R Y) = Y` strictly for every `Y`, hence `R` is injective on objects,
and `L (R (L X)) = L X` and `R (L (R Y)) = R Y` hold as equalities of objects. If moreover `L` is
fully faithful (an adjoint equivalence), then `R (L X) = X` as well, so `L` is a bijection on objects.
-/

namespace OMA.S_mo_498332

open CategoryTheory

theorem main : ∀ (C D : Type) [Category.{0} C] [Category.{0} D],
    Skeletal C → Skeletal D → ∀ (L : C ⥤ D) (R : D ⥤ C), Nonempty (L ⊣ R) → Functor.Full R → Functor.Faithful R →
      ((∀ Y : D, L.obj (R.obj Y) = Y) ∧ (∀ a b : D, R.obj a = R.obj b → a = b) ∧
        (∀ X : C, L.obj (R.obj (L.obj X)) = L.obj X) ∧
        (∀ Y : D, R.obj (L.obj (R.obj Y)) = R.obj Y)) ∧
      (Functor.Full L → Functor.Faithful L → ∀ X : C, R.obj (L.obj X) = X) := by
  sorry

end OMA.S_mo_498332
