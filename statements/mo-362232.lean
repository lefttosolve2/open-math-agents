import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Small sheaves on big sites

Source: https://mathoverflow.net/questions/362232

On the big fppf site of schemes (`AlgebraicGeometry.Scheme.fppfTopology`), a sheaf of sets is
called *small* if it is a colimit in the category of fppf sheaves of a small diagram of
representable sheaves. The question asks whether all fppf sheaves on the big fppf site are small.
-/

namespace OMA.S_mo_362232

open AlgebraicGeometry CategoryTheory

universe u v

/-- A sheaf of sets `F` on a subcanonical site `(C, K)` with `Type u`-small hom-sets is *small*
if it is a colimit in `Sheaf K (Type u)` of a `Type u`-small diagram whose objects are
representable sheaves. -/
def IsSmallSheaf {C : Type v} [Category.{u, v} C] (K : GrothendieckTopology C)
    [K.Subcanonical] (F : Sheaf K (Type u)) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (D : J ⥤ Sheaf K (Type u)),
    (∀ j : J, ∃ X : C, Nonempty (D.obj j ≅ K.yoneda.obj X)) ∧
    ∃ c : Limits.Cocone D, Nonempty (Limits.IsColimit c) ∧ Nonempty (c.pt ≅ F)

/-- Are all fppf sheaves of sets on the big fppf site of schemes small, i.e., colimits of small
diagrams of representable sheaves? -/
theorem main :
    ∀ F : Sheaf Scheme.fppfTopology.{u} (Type u),
      IsSmallSheaf Scheme.fppfTopology.{u} F := by
  sorry

end OMA.S_mo_362232
