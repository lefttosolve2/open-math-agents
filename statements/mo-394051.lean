import Mathlib

/-!
# Under what hypotheses can a limit of presheaf categories, in $\mathsf{CAT}$, be computed as presheaves on a colimit

Source: https://mathoverflow.net/questions/394051
Credit: @marcusbuffett
-/

namespace OMA.S_mo_394051

open scoped BigOperators

universe u

open CategoryTheory CategoryTheory.Limits MonoidalClosed

/-- The category of presheaves on a small category. ULiftHom presents the
ordinary category of sets in the same hom universe as the large category Cat. -/
def presheaves : Cat.{u + 1, u + 1}ᵒᵖ ⥤ Cat.{u + 1, u + 1} :=
  Cat.opFunctor.op ⋙ internalHom.flip.obj (Cat.of (ULiftHom.{u + 1} (Type u)))

/-- A conical limit of presheaf categories and restriction functors is the
presheaf category on the corresponding colimit of categories. -/
theorem main :
    ∀ {J : Type*} [Category J] (D : J ⥤ Cat.{u + 1, u + 1})
    (c : Cocone D) (hc : IsColimit c),
    Nonempty (IsLimit (presheaves.mapCone c.op)) := by sorry

end OMA.S_mo_394051
