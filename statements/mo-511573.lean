import Mathlib

namespace OMA.S_mo_511573

open CategoryTheory

universe u

/-- The full subcategory of free abelian groups with carriers in universe u. -/
abbrev FreeAb : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun A : AddCommGrpCat.{u} => Module.Free ℤ A)

/-- The opposite category is inaccessible for small diagrams in the same universe. -/
theorem main : ¬ IsAccessibleCategory.{u} (FreeAb.{u})ᵒᵖ := by sorry

end OMA.S_mo_511573
