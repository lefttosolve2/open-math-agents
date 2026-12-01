import Mathlib.CategoryTheory.Adjunction.Basic

open CategoryTheory

namespace OMA.S_mo_408345

variable {C D : Type*} [Category C] [Category D]
variable {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
variable {A A' : C} {B : D}
variable (i : A ⟶ A') (f : A ⟶ U.obj B) (r : A' ⟶ U.obj B)

theorem main :
    (i ≫ r = f) ↔
      (F.map i ≫ (adj.homEquiv A' B).symm r = (adj.homEquiv A B).symm f) := by
  sorry

end OMA.S_mo_408345
