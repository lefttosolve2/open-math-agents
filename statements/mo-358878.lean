import Mathlib

namespace OMA.S_mo_358878

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor
open AlgebraicGeometry

universe v u vX uX vY uY

section

variable {C : Type u} [Category.{v} C]
variable {X : Type uX} [Category.{vX} X] {Y : Type uY} [Category.{vY} Y]

/-- A functor over the base, with the commuting triangle of a 1-morphism. -/
structure FunctorOver (pX : X ⥤ C) (pY : Y ⥤ C) where
  functor : X ⥤ Y
  over_base : functor ⋙ pY = pX

/-- The category over the base is represented by an object of the base. -/
def RepresentableOver (pX : X ⥤ C) : Prop :=
  ∃ V : C, ∃ e : X ≌ Over V, Nonempty (e.functor ⋙ Over.forget V ≅ pX)

/-- Definition (1), with the pullback of the given morphism along the test morphism. -/
def RepresentableMorphism {pX : X ⥤ C} {pY : Y ⥤ C}
    (F : FunctorOver pX pY) : Prop :=
  ∀ (U : C) (G : FunctorOver (Over.forget U) pY),
    RepresentableOver (CategoricalPullback.π₂ F.functor G.functor)

end

section

variable {S : Scheme.{u}}
variable {X : Type uX} [Category.{vX} X] {Y : Type uY} [Category.{vY} Y]

/-- Definition (3), with the base change represented by a scheme on the site of S-schemes. -/
def RepresentableBySchemes {pX : X ⥤ Over S} {pY : Y ⥤ Over S}
    (f : FunctorOver pX pY) : Prop :=
  ∀ (U : Over S) (y : FunctorOver (Over.forget U) pY),
    ∃ (V : Over S) (e : CategoricalPullback f.functor y.functor ≌ Over V),
      Nonempty (e.functor ⋙ Over.forget V ≅
        CategoricalPullback.π₂ f.functor y.functor ⋙ Over.forget U)

end

/-- The fibers of a contravariant category-valued pseudofunctor are groupoids. -/
def HasGroupoidFibers {C : Type u} [Category.{v} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vX, uX}) : Prop :=
  ∀ (U : C) ⦃a b : X.obj ⟨Opposite.op U⟩⦄ (g : a ⟶ b), IsIso g

/--
Source https://mathoverflow.net/questions/358878, asked by Conjecture.

For a morphism of stacks in groupoids over a scheme S, representability as a
morphism of categories fibred in groupoids over the category of S-schemes is
equivalent to representability by schemes.

In the first bullet, the test morphism G is pulled back along F, using the
correction in answer https://mathoverflow.net/questions/358878/358899#358899
and the cited definition at https://stacks.math.columbia.edu/tag/02Y4.
The resulting projection is tested for representability over the slice over U.
The third bullet tests all S-schemes U, viewed as the slice categories over U
in the category of S-schemes. It asks whether the base change, viewed on the
original site, comes from an S-scheme. The stack convention is the big
fppf topology, as in https://stacks.math.columbia.edu/tag/04ST. Stacks are
presented via contravariant pseudofunctors with groupoid fibers and effective
descent. Functors over the base commute strictly with the projections. They
preserve cartesian arrows because every arrow of a category fibred in groupoids
is cartesian. The Lean pullback is the category of pairs equipped with an
isomorphism in the target. Pulling back the first component along the
underlying base isomorphism gives the equivalent model with both components
over the same base object and a vertical isomorphism. Representing
equivalences commute with the projection up to natural isomorphism.

Not stated here: the comparison with definition (2), which concerns
representability by algebraic spaces and is addressed separately in the comments.

Controls: in the case of a morphism of schemes V₀ → W and a test map U → W,
both definitions give the slice over V₀ ×[W] U. For the identity of a stack
both give the slice over U. These are categorical checks with no numerical inputs.
-/
theorem main :
    ∀ (S : Scheme.{u})
      (X : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{vX, uX})
      (Y : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{vY, uY}),
    HasGroupoidFibers X → HasGroupoidFibers Y →
    ∀ [X.IsStack (Scheme.fppfTopology.over S)] [Y.IsStack (Scheme.fppfTopology.over S)]
      (f : FunctorOver (CoGrothendieck.forget X) (CoGrothendieck.forget Y)),
    RepresentableMorphism f ↔ RepresentableBySchemes f := by
  sorry

end OMA.S_mo_358878
