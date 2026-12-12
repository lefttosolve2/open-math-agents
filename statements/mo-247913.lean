import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# MathOverflow 247913: Smooth submersions — largest universal subclass of regular epimorphisms?

In the smooth category (finite-dimensional second-countable Hausdorff `C^∞` real manifolds without
boundary and `C^∞` maps), pullbacks of regular epimorphisms need not exist in general, whereas
pullbacks along surjective submersions always exist, remain surjective submersions, and every
surjective submersion is a regular epimorphism. Thus surjective submersions form a universal
(pullback-stable) subclass of the class of regular epimorphisms. This formalizes whether the class
of surjective submersions is the largest universal subclass of the regular epimorphisms in the
smooth category.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace OMA.S_mo_247913

/-- A finite-dimensional second-countable Hausdorff `C^∞` real manifold without boundary. -/
structure SmoothMan where
  carrier : Type
  dim : ℕ
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) carrier]
  [manifold : IsManifold (𝓡 dim) ∞ carrier]

instance instTopologicalSpaceCarrier (M : SmoothMan) : TopologicalSpace M.carrier := M.top

instance instT2SpaceCarrier (M : SmoothMan) : T2Space M.carrier := M.t2

instance instSecondCountableCarrier (M : SmoothMan) : SecondCountableTopology M.carrier :=
  M.secondCountable

instance instChartedSpaceCarrier (M : SmoothMan) :
    ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.carrier := M.charted

instance instIsManifoldCarrier (M : SmoothMan) : IsManifold (𝓡 M.dim) ∞ M.carrier := M.manifold

/-- A `C^∞` map between finite-dimensional smooth manifolds. -/
structure SmoothHom (M N : SmoothMan) where
  toFun : M.carrier → N.carrier
  contMDiff_toFun : ContMDiff (𝓡 M.dim) (𝓡 N.dim) ∞ toFun

/-- The category of finite-dimensional second-countable Hausdorff `C^∞` real manifolds without
boundary and `C^∞` maps. -/
instance instCategorySmoothMan : Category SmoothMan where
  Hom := SmoothHom
  id _ := ⟨id, contMDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff_toFun.comp f.contMDiff_toFun⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A smooth map is a submersion if its differential is surjective at every point. -/
def IsSubmersion {M N : SmoothMan} (f : M ⟶ N) : Prop :=
  ∀ x : M.carrier, Function.Surjective (mfderiv (𝓡 M.dim) (𝓡 N.dim) f.toFun x)

/-- The morphism property of surjective submersions in `SmoothMan`. -/
def surjectiveSubmersions : MorphismProperty SmoothMan :=
  fun _ _ f => Function.Surjective f.toFun ∧ IsSubmersion f

/-- The morphism property of regular epimorphisms in `SmoothMan`. -/
def regularEpimorphisms : MorphismProperty SmoothMan :=
  fun _ _ f => Nonempty (RegularEpi f)

/-- A morphism property `P` on `SmoothMan` is a universal (pullback-stable) subclass of the class
of regular epimorphisms if every morphism in `P` is a regular epimorphism, pullbacks along every
morphism in `P` exist along arbitrary morphisms in `SmoothMan`, and `P` is stable under base
change. -/
def IsUniversalSubclassOfRegularEpis (P : MorphismProperty SmoothMan) : Prop :=
  P ≤ regularEpimorphisms ∧
    (∀ ⦃E B B' : SmoothMan⦄ (f : E ⟶ B) (g : B' ⟶ B), P f → HasPullback g f) ∧
    P.IsStableUnderBaseChange

/-- The class of surjective submersions is the largest universal subclass of the regular
epimorphisms in the smooth category. -/
theorem main :
    IsUniversalSubclassOfRegularEpis surjectiveSubmersions ∧
      ∀ P : MorphismProperty SmoothMan,
        IsUniversalSubclassOfRegularEpis P → P ≤ surjectiveSubmersions := by
  sorry

end OMA.S_mo_247913
