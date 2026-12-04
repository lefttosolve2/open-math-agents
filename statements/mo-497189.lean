import Mathlib

/-!
# Cosheaves have enough projectives?

Source: https://mathoverflow.net/questions/497189
Credit: @bufoproover

For an arbitrary topological space X and an arbitrary unital ring R, does the
category of cosheaves of R-modules on X have enough projectives? No separation
condition is imposed on X, and R need not be commutative.

An R-module means a left R-module. A cosheaf is a covariant functor F from the
category of open subsets of X and inclusions to the category of R-modules.
For every open cover of an open set U, the maps to F(U) must exhibit F(U) as
the colimit of F on the opens contained in some member of the cover, with
inclusions as arrows. This includes the empty cover of the empty open set.
The gluing condition is expressed by the sheaf condition on the opposite
functor. Module carriers lie in an arbitrary universe at least as large as
the universes of X and R.

The question is stated affirmatively: every cosheaf F admits an epimorphism
P ⟶ F from a projective cosheaf P. Morphisms are natural transformations,
and both epimorphism and projectivity are taken in the cosheaf category.
-/

namespace OMA.S_mo_497189

open CategoryTheory TopologicalSpace

abbrev ModuleCosheaf.{u, v, w} (X : Type u) [TopologicalSpace X]
    (R : Type v) [Ring R] :=
  ObjectProperty.FullSubcategory
    (fun F : Opens X ⥤ ModuleCat.{max u v w} R =>
      Presheaf.IsSheaf (Opens.grothendieckTopology X) F.op)

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] (R : Type*) [Ring R],
      EnoughProjectives (ModuleCosheaf.{_, _, _} X R) := by
  sorry

end OMA.S_mo_497189
