import Mathlib

/-!
# Is the derived category of sheaves localised at pointwise homotopy equivalences locally small?

Source: https://mathoverflow.net/questions/468408

For a topological space `X` and a commutative ring `k`, let `K⁺(X; k)` be the homotopy category of
bounded-below cochain complexes of sheaves of `k`-modules on `X`, and let `G⁺(X; k)` be its
localization (Verdier quotient) at the class of pointwise (stalkwise) homotopy equivalences, i.e.,
morphisms inducing homotopy equivalences on stalks at every `x ∈ X` (equivalently, the Verdier
quotient by the null system of bounded-below complexes whose stalk complex at every `x ∈ X` is
contractible). This formalizes the affirmative answer: `G⁺(X; k)` is locally small in the base
universe `u`.
-/

namespace OMA.S_mo_468408

open CategoryTheory Limits

universe u

/-- A cochain complex of sheaves of `k`-modules on `X` (viewed in the homotopy category) is
bounded below if its terms vanish below some degree `n₀ : ℤ`. -/
def isBoundedBelow (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k] :
    ObjectProperty (HomotopyCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X))
      (ComplexShape.up ℤ)) :=
  fun K => ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → IsZero (K.as.X n)

/-- The bounded-below homotopy category `K⁺(X; k)` of cochain complexes of sheaves of `k`-modules
on `X`. -/
abbrev KPlus (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k] :=
  (isBoundedBelow X k).FullSubcategory

/-- The stalk functor `Sh(X; k) ⥤ Mod_k` at a point `x : X`. -/
noncomputable abbrev stalkSheafFunctor (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k]
    (x : X) : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X) ⥤ ModuleCat.{u} k :=
  TopCat.Sheaf.forget (ModuleCat.{u} k) (TopCat.of X) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) (x : TopCat.of X)

/-- The class of pointwise (stalkwise) homotopy equivalences in `K⁺(X; k)`: morphisms inducing an
isomorphism in the homotopy category `K(Mod_k)` on stalks at every point `x : X`. -/
def pointwiseHomotopyEquiv (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k] :
    MorphismProperty (KPlus X k) :=
  fun _ _ f => ∀ x : X,
    IsIso (((stalkSheafFunctor X k x).mapHomotopyCategory (ComplexShape.up ℤ)).map f.hom)

/-- Iversen's intermediate derived category `G⁺(X; k)`, the localization of `K⁺(X; k)` at pointwise
homotopy equivalences, is locally small for every topological space `X` and commutative ring `k`. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k],
      LocallySmall.{u} (pointwiseHomotopyEquiv X k).Localization := by
  sorry

end OMA.S_mo_468408
