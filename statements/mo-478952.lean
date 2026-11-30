import Mathlib

/-!
# Cartesian functors between fibrations

MathOverflow question 478952 and the negative answer by Alec Rhea.
https://mathoverflow.net/questions/478952

The proposed closure property says that a functor over a common base,
preserving Cartesian arrows between two Grothendieck fibrations, is itself
a Grothendieck fibration.
-/

namespace OMA.S_mo_478952

open CategoryTheory

theorem main :
    ∀ (B E D : Type) [SmallCategory B] [SmallCategory E] [SmallCategory D]
      (P : E ⥤ B) (Q : D ⥤ B) (F : D ⥤ E),
      F ⋙ P = Q → P.IsFibered → Q.IsFibered →
      (∀ {r s : B} {x y : D} (f : r ⟶ s) (g : x ⟶ y),
        Q.IsCartesian f g → P.IsCartesian f (F.map g)) →
      F.IsFibered := by
  sorry

end OMA.S_mo_478952
