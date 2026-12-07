import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Is CosimplicialAlgebras left proper?

Source: https://mathoverflow.net/questions/36802

We formalize the question asking whether the standard model category structure on cosimplicial
commutative `k`-algebras `CosimplicialObject (CommAlgCat k)` (Toen, Champs affines, Selecta Math.
12 (2006), Def. 2.1.1 and Thm. 2.1.2) is left proper:
- weak equivalences are morphisms whose underlying cosimplicial `k`-module morphism induces a
  quasi-isomorphism of cochain complexes (equivalently on normalized cochain complexes by the
  Dold-Kan correspondence);
- fibrations are degreewise surjective morphisms;
- cofibrations are morphisms having the left lifting property with respect to all trivial
  fibrations (morphisms that are both fibrations and weak equivalences);
- left properness asserts that in every pushout square, the pushout of a weak equivalence along a
  cofibration is again a weak equivalence.
-/

namespace OMA.S_mo_36802

open AlgebraicTopology CategoryTheory

/-- The forgetful functor from commutative `k`-algebras to `k`-modules. -/
noncomputable def forgetToModule (k : Type) [CommRing k] :
    CommAlgCat.{0} k ⥤ ModuleCat.{0} k :=
  forget₂ (CommAlgCat.{0} k) (AlgCat.{0} k) ⋙ forget₂ (AlgCat.{0} k) (ModuleCat.{0} k)

/-- The associated cochain complex functor on cosimplicial commutative `k`-algebras. -/
noncomputable def toCochainComplex (k : Type) [CommRing k] :
    CosimplicialObject (CommAlgCat.{0} k) ⥤ CochainComplex (ModuleCat.{0} k) ℕ :=
  (CosimplicialObject.whiskering (CommAlgCat.{0} k) (ModuleCat.{0} k)).obj (forgetToModule k) ⋙
    alternatingCofaceMapComplex (ModuleCat.{0} k)

/-- Weak equivalences in `CosimplicialObject (CommAlgCat k)`: morphisms inducing a
quasi-isomorphism of associated cochain complexes of `k`-modules. -/
def cosimpAlgWeakEquiv (k : Type) [CommRing k] :
    MorphismProperty (CosimplicialObject (CommAlgCat.{0} k)) :=
  fun _ _ f => QuasiIso ((toCochainComplex k).map f)

/-- Fibrations in `CosimplicialObject (CommAlgCat k)`: degreewise surjective morphisms. -/
def cosimpAlgFibration (k : Type) [CommRing k] :
    MorphismProperty (CosimplicialObject (CommAlgCat.{0} k)) :=
  fun _ _ f => ∀ n : SimplexCategory, Function.Surjective (f.app n)

/-- Trivial fibrations in `CosimplicialObject (CommAlgCat k)`: morphisms that are both fibrations
and weak equivalences. -/
def cosimpAlgTrivialFibration (k : Type) [CommRing k] :
    MorphismProperty (CosimplicialObject (CommAlgCat.{0} k)) :=
  cosimpAlgFibration k ⊓ cosimpAlgWeakEquiv k

/-- Cofibrations in `CosimplicialObject (CommAlgCat k)`: morphisms with the left lifting property
against all trivial fibrations. -/
def cosimpAlgCofibration (k : Type) [CommRing k] :
    MorphismProperty (CosimplicialObject (CommAlgCat.{0} k)) :=
  (cosimpAlgTrivialFibration k).llp

/-- Left properness of the model category structure on `CosimplicialObject (CommAlgCat k)`:
pushouts of weak equivalences along cofibrations are weak equivalences. -/
def IsLeftProperCosimpCommAlg (k : Type) [CommRing k] : Prop :=
  ∀ ⦃Z X Y P : CosimplicialObject (CommAlgCat.{0} k)⦄
    (f : Z ⟶ X) (g : Z ⟶ Y) (inl : X ⟶ P) (inr : Y ⟶ P),
    cosimpAlgWeakEquiv k f → cosimpAlgCofibration k g →
    IsPushout f g inl inr → cosimpAlgWeakEquiv k inr

theorem main :
    ∀ (k : Type) [Field k], IsLeftProperCosimpCommAlg k := by
  sorry

end OMA.S_mo_36802
