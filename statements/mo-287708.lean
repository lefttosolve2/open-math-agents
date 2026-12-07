import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
/-!
# Two questions regarding flat fibre bundles and the corresponding group action on the fibre

Source: https://mathoverflow.net/questions/287708
Author: ort96

Let `F`, `B` be smooth, closed manifolds and `φ : π₁(B) → Aut(F)` a smooth group action of the
fundamental group of `B` on `F`. Consider the flat fibre bundle `E_φ := B̃ ×_{π₁(B)} F`, where `B̃`
is the universal cover of `B`. Call two `π₁(B)`-actions `φ₁, φ₂` on `F` equivalent if the
corresponding bundles `E_{φ₁}, E_{φ₂}` are homotopy equivalent as fibre bundles over `B` (meaning
there is a homotopy equivalence with respect to fibre-preserving homotopies).

Are the following two statements true?

1. If `F` is Riemannian and `φ` acts by isometries, `φ : π₁(B) → Iso(F)`, then `φ` is equivalent
   to an action `φ'` that is finite, i.e. factors through a finite subgroup
   `φ' : π₁(B) → H ⊂ Aut(F)`.
2. If the induced actions of `φ₁, φ₂` on all homotopy and (co-)homology groups of `F` are
   identical, then `φ₁` and `φ₂` are equivalent.
-/

namespace OMA.S_mo_287708

open AlgebraicTopology CategoryTheory ContDiff Manifold Topology.Homotopy unitInterval
open scoped Bundle

/-- The group `Aut(F)` of smooth (`C^∞`) self-diffeomorphisms of a `d`-dimensional smooth
manifold `F`, with group multiplication given by composition. -/
abbrev SmoothAut (d : ℕ) (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F] : Type :=
  Diffeomorph (𝓡 d) (𝓡 d) F F ∞

/-- Group structure on `SmoothAut d F` with `(φ * ψ) y = φ (ψ y)`. -/
noncomputable instance instGroupSmoothAut (d : ℕ) (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) F] : Group (SmoothAut d F) where
  mul φ ψ := ψ.trans φ
  one := Diffeomorph.refl (𝓡 d) F ∞
  inv φ := φ.symm
  mul_assoc _ _ _ := Diffeomorph.ext fun _ => rfl
  one_mul _ := Diffeomorph.ext fun _ => rfl
  mul_one _ := Diffeomorph.ext fun _ => rfl
  inv_mul_cancel φ := Diffeomorph.ext φ.left_inv

/-- A universal covering space `B̃ → B` of a space `B` based at `b₀`, equipped with its canonical
right deck transformation action of `π₁(B, b₀)` characterized by path lifting of based loops.
(Recall that in Mathlib's `FundamentalGroup`, `g * h` is path concatenation `h.trans g`, so
endpoint transport of lifted loops defines a right action `deck x (g * h) = deck (deck x g) h`.) -/
structure UniversalCoverData (B : Type) [TopologicalSpace B] (b₀ : B) where
  Bt : Type
  [topBt : TopologicalSpace Bt]
  [pathConn : PathConnectedSpace Bt]
  [locPathConn : LocallyPathConnectedSpace Bt]
  [simplyConn : SimplyConnectedSpace Bt]
  proj : Bt → B
  isCovering : IsCoveringMap proj
  base : Bt
  proj_base : proj base = b₀
  deck : Bt → FundamentalGroup B b₀ → Bt
  continuous_deck : ∀ g, Continuous fun x => deck x g
  proj_deck : ∀ x g, proj (deck x g) = proj x
  deck_one : ∀ x, deck x 1 = x
  deck_mul : ∀ x g h, deck x (g * h) = deck (deck x g) h
  deck_base : ∀ γ : Path b₀ b₀,
    ∃ γt : Path base (deck base (FundamentalGroup.fromPath ⟦γ⟧)),
      ∀ t, proj (γt t) = γ t

/-- Underlying topology on `U.Bt`. -/
instance instTopUniversalCover {B : Type} [TopologicalSpace B] {b₀ : B}
    (U : UniversalCoverData B b₀) : TopologicalSpace U.Bt :=
  U.topBt

/-- Path-connectedness of `U.Bt`. -/
instance instPathConnUniversalCover {B : Type} [TopologicalSpace B] {b₀ : B}
    (U : UniversalCoverData B b₀) : PathConnectedSpace U.Bt :=
  U.pathConn

/-- Local path-connectedness of `U.Bt`. -/
instance instLocPathConnUniversalCover {B : Type} [TopologicalSpace B] {b₀ : B}
    (U : UniversalCoverData B b₀) : LocallyPathConnectedSpace U.Bt :=
  U.locPathConn

/-- Simple connectedness of `U.Bt`. -/
instance instSimplyConnUniversalCover {B : Type} [TopologicalSpace B] {b₀ : B}
    (U : UniversalCoverData B b₀) : SimplyConnectedSpace U.Bt :=
  U.simplyConn

/-- The equivalence relation `(x̃ · g, y) ~ (x̃, φ(g)(y))` on `B̃ × F` defining the flat fibre
bundle `E_φ := B̃ ×_{π₁(B)} F`, written equivalently as `p = (q.1 · g, φ(g)⁻¹(q.2))`. -/
def flatBundleSetoid {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ : FundamentalGroup B b₀ →* SmoothAut dF F) :
    Setoid (U.Bt × F) where
  r p q := ∃ g : FundamentalGroup B b₀, p = (U.deck q.1 g, (φ g)⁻¹ q.2)
  iseqv :=
    { refl := fun q =>
        ⟨1, Prod.ext (U.deck_one q.1).symm
          (congrArg (fun ψ : SmoothAut dF F => ψ q.2)
            ((congrArg Inv.inv φ.map_one).trans inv_one)).symm⟩
      symm := fun {_ q} ⟨g, hp⟩ =>
        ⟨g⁻¹, hp.symm ▸ Prod.ext
          (((U.deck_mul q.1 g g⁻¹).symm.trans
            (congrArg (U.deck q.1) (mul_inv_cancel g))).trans (U.deck_one q.1)).symm
          ((congrArg (fun ψ : SmoothAut dF F => ψ ((φ g)⁻¹ q.2))
            ((congrArg Inv.inv (φ.map_inv g)).trans (inv_inv (φ g)))).trans
              ((φ g).right_inv q.2)).symm⟩
      trans := fun {_ _ r} ⟨g, hp⟩ ⟨h, hq⟩ =>
        ⟨h * g, hp.trans (hq.symm ▸ Prod.ext
          (U.deck_mul r.1 h g).symm
          (congrArg (fun ψ : SmoothAut dF F => ψ r.2)
            ((congrArg Inv.inv (φ.map_mul h g)).trans (mul_inv_rev (φ h) (φ g)))).symm)⟩ }

/-- The total space of the flat fibre bundle `E_φ := B̃ ×_{π₁(B)} F` with the quotient topology. -/
def FlatBundle {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ : FundamentalGroup B b₀ →* SmoothAut dF F) : Type :=
  Quotient (flatBundleSetoid U φ)

/-- Quotient topology on `FlatBundle U φ`. -/
instance instTopologicalSpaceFlatBundle {dF : ℕ} {B F : Type} [TopologicalSpace B]
    [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ : FundamentalGroup B b₀ →* SmoothAut dF F) :
    TopologicalSpace (FlatBundle U φ) :=
  instTopologicalSpaceQuotient

/-- Bundle projection `E_φ → B` sending `[x̃, y]` to `proj(x̃)`. -/
def flatBundleProj {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ : FundamentalGroup B b₀ →* SmoothAut dF F) :
    FlatBundle U φ → B :=
  Quotient.lift (fun p : U.Bt × F => U.proj p.1)
    fun _ q ⟨g, hp⟩ => (congrArg (fun z : U.Bt × F => U.proj z.1) hp).trans (U.proj_deck q.1 g)

/-- Two maps `f₀, f₁ : E_{φ₁} → E_{φ₂}` are fibre-homotopic over `B` if there is a continuous
homotopy `H : I × E_{φ₁} → E_{φ₂}` from `f₀` to `f₁` preserving fibres over `B` at every time. -/
def IsFibreHomotopic {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ₁ φ₂ : FundamentalGroup B b₀ →* SmoothAut dF F)
    (f₀ f₁ : FlatBundle U φ₁ → FlatBundle U φ₂) : Prop :=
  ∃ H : C(I × FlatBundle U φ₁, FlatBundle U φ₂),
    (∀ e, H (0, e) = f₀ e) ∧
    (∀ e, H (1, e) = f₁ e) ∧
    (∀ t e, flatBundleProj U φ₂ (H (t, e)) = flatBundleProj U φ₁ e)

/-- Two smooth `π₁(B)`-actions `φ₁, φ₂` on `F` are equivalent if `E_{φ₁}` and `E_{φ₂}` are
homotopy equivalent as fibre bundles over `B` (with respect to fibre-preserving homotopies). -/
def AreEquivalentActions {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (U : UniversalCoverData B b₀) (φ₁ φ₂ : FundamentalGroup B b₀ →* SmoothAut dF F) : Prop :=
  ∃ (f : C(FlatBundle U φ₁, FlatBundle U φ₂)) (g : C(FlatBundle U φ₂, FlatBundle U φ₁)),
    (∀ e, flatBundleProj U φ₂ (f e) = flatBundleProj U φ₁ e) ∧
    (∀ e, flatBundleProj U φ₁ (g e) = flatBundleProj U φ₂ e) ∧
    IsFibreHomotopic U φ₁ φ₁ (fun e => g (f e)) id ∧
    IsFibreHomotopic U φ₂ φ₂ (fun e => f (g e)) id

/-- A smooth self-diffeomorphism `ψ` of a Riemannian manifold `F` is an isometry if its
differential preserves the Riemannian inner product on every tangent space. -/
def IsRiemannianIsometry (dF : ℕ) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] [IsManifold (𝓡 dF) ∞ F]
    [Bundle.RiemannianBundle (fun x : F => TangentSpace (𝓡 dF) x)]
    (ψ : SmoothAut dF F) : Prop :=
  ∀ (y : F) (u v : TangentSpace (𝓡 dF) y),
    inner ℝ (mfderiv (𝓡 dF) (𝓡 dF) ψ y u) (mfderiv (𝓡 dF) (𝓡 dF) ψ y v) =
    inner ℝ u v

/-- An action `φ' : π₁(B) → Aut(F)` is finite if it factors through a finite subgroup
`H ⊂ Aut(F)`. -/
def FactorsThroughFiniteSubgroup {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (φ' : FundamentalGroup B b₀ →* SmoothAut dF F) : Prop :=
  ∃ H : Subgroup (SmoothAut dF F), Finite H ∧ ∀ g, φ' g ∈ H

/-- Postcomposition of an `n`-dimensional based loop `γ : (I^n, ∂I^n) → (F, y)` with a continuous
map `f : C(F, F)`. -/
def mapGenLoop {F : Type} [TopologicalSpace F] {n : ℕ} {y : F}
    (f : C(F, F)) (γ : Ω^ (Fin n) F y) : Ω^ (Fin n) F (f y) :=
  ⟨f.comp γ.1, fun s hs => congrArg f (γ.2 s hs)⟩

/-- Homotopy of `n`-dimensional based loops `α ∈ Ω^n(F, y₁)` and `β ∈ Ω^n(F, y₂)` along a
basepoint path `η : Path y₁ y₂`, expressing path-transport equality `η_#([α]) = [β]` in
`π_n(F, y₂)` for `n ≥ 1`. -/
def IsGenLoopHomotopicAlong {F : Type} [TopologicalSpace F] {n : ℕ} {y₁ y₂ : F}
    (η : Path y₁ y₂) (α : Ω^ (Fin n) F y₁) (β : Ω^ (Fin n) F y₂) : Prop :=
  ∃ H : C(I × (Fin n → I), F),
    (∀ s, H (0, s) = α s) ∧
    (∀ s, H (1, s) = β s) ∧
    (∀ t, ∀ s ∈ Cube.boundary (Fin n), H (t, s) = η t)

/-- The `n`-th singular cohomology functor `X ↦ H^n(X; A) = H^n(Hom_ℤ(C_*(X; ℤ), A))` on
topological spaces with coefficients in an abelian group `A`. -/
noncomputable def singularCohomologyFunctor (n : ℕ) (A : AddCommGrpCat.{0}) :
    (TopCat.{0})ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ((singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).op ⋙
    HomologicalComplex.opFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ) ⋙
    (preadditiveYoneda.obj A).mapHomologicalComplex (ComplexShape.down ℕ).symm ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ).symm n

/-- Continuous self-map of `F` underlying a smooth self-diffeomorphism `ψ ∈ Aut(F)`. -/
noncomputable def smoothAutToCMap {dF : ℕ} {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] (ψ : SmoothAut dF F) : C(F, F) :=
  ⟨ψ, ψ.continuous⟩

/-- Two smooth actions `φ₁, φ₂ : π₁(B) → Aut(F)` induce identical actions on all homotopy groups
(`π₀(F)` and `π_n(F)` for all `n ≥ 1`, up to basepoint-change path transport for unbased maps),
all singular homology groups `H_n(F; A)`, and all singular cohomology groups `H^n(F; A)` (for all
`n : ℕ` and all coefficient abelian groups `A`). -/
def HaveSameInducedActions {dF : ℕ} {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {b₀ : B}
    (φ₁ φ₂ : FundamentalGroup B b₀ →* SmoothAut dF F) : Prop :=
  ∀ g : FundamentalGroup B b₀,
    (∀ c : ZerothHomotopy F,
      @Quotient.map' F F (pathSetoid F) (pathSetoid F) (φ₁ g)
        (fun _ _ h => Joined.map h (φ₁ g).continuous) c =
      @Quotient.map' F F (pathSetoid F) (pathSetoid F) (φ₂ g)
        (fun _ _ h => Joined.map h (φ₂ g).continuous) c) ∧
    (∀ y : F, ∃ η : Path (φ₁ g y) (φ₂ g y), ∀ n : ℕ, 1 ≤ n → ∀ γ : Ω^ (Fin n) F y,
      IsGenLoopHomotopicAlong η
        (mapGenLoop (smoothAutToCMap (φ₁ g)) γ)
        (mapGenLoop (smoothAutToCMap (φ₂ g)) γ)) ∧
    (∀ (A : AddCommGrpCat.{0}) (n : ℕ),
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj A).map
        (TopCat.ofHom (smoothAutToCMap (φ₁ g))) =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj A).map
        (TopCat.ofHom (smoothAutToCMap (φ₂ g)))) ∧
    (∀ (A : AddCommGrpCat.{0}) (n : ℕ),
      (singularCohomologyFunctor n A).map
        (Opposite.op (TopCat.ofHom (smoothAutToCMap (φ₁ g)))) =
      (singularCohomologyFunctor n A).map
        (Opposite.op (TopCat.ofHom (smoothAutToCMap (φ₂ g)))))

/-- Statement 1: every smooth isometric `π₁(B)`-action on a closed Riemannian manifold `F` over a
closed smooth manifold `B` is equivalent to a smooth action factoring through a finite subgroup of
`Aut(F)`. -/
def FirstStatement : Prop :=
  ∀ (dB dF : ℕ) (B F : Type)
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin dB)) B] [IsManifold (𝓡 dB) ∞ B]
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [CompactSpace F] [Nonempty F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] [IsManifold (𝓡 dF) ∞ F]
    [Bundle.RiemannianBundle (fun x : F => TangentSpace (𝓡 dF) x)]
    [IsContMDiffRiemannianBundle (𝓡 dF) ∞ (EuclideanSpace ℝ (Fin dF))
      (fun x : F => TangentSpace (𝓡 dF) x)]
    (b₀ : B) (U : UniversalCoverData B b₀)
    (φ : FundamentalGroup B b₀ →* SmoothAut dF F),
    (∀ g, IsRiemannianIsometry dF (φ g)) →
    ∃ φ' : FundamentalGroup B b₀ →* SmoothAut dF F,
      FactorsThroughFiniteSubgroup φ' ∧ AreEquivalentActions U φ φ'

/-- Statement 2: if two smooth `π₁(B)`-actions `φ₁, φ₂` on a closed smooth manifold `F` over a
closed smooth manifold `B` induce identical actions on all homotopy, singular homology, and
singular cohomology groups of `F`, then `φ₁` and `φ₂` are equivalent. -/
def SecondStatement : Prop :=
  ∀ (dB dF : ℕ) (B F : Type)
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    [ConnectedSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin dB)) B] [IsManifold (𝓡 dB) ∞ B]
    [TopologicalSpace F] [T2Space F] [SecondCountableTopology F] [CompactSpace F] [Nonempty F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] [IsManifold (𝓡 dF) ∞ F]
    (b₀ : B) (U : UniversalCoverData B b₀)
    (φ₁ φ₂ : FundamentalGroup B b₀ →* SmoothAut dF F),
    HaveSameInducedActions φ₁ φ₂ →
    AreEquivalentActions U φ₁ φ₂

theorem main : FirstStatement ∧ SecondStatement := by
  sorry

end OMA.S_mo_287708
