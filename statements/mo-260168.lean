import Mathlib

/-!
# Cocompleteness of filtered colimits of categories

https://mathoverflow.net/questions/260168

The question asks whether a filtered colimit in the category of small
categories must be cocomplete if each category in the diagram is cocomplete.
-/

namespace OMA.S_mo_260168

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ Cat.{0, 0})
      (c : Cocone F), (∀ j, HasColimits (F.obj j)) →
      Nonempty (IsColimit c) → HasColimits c.pt := by
  sorry

end OMA.S_mo_260168
