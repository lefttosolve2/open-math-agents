import Mathlib

/-!
# Extending linear algebraic group actions (MO 327215)

Source: https://mathoverflow.net/questions/327215

Given a linear algebraic group `G` acting birationally on a complete variety `X` over `ℂ`,
we ask whether there exists a variety `Y` equipped with a regular action of `G` and a regular
`G`-equivariant birational morphism `φ : Y → X`, with particular focus on `G = 𝔾_m` and the
parallel complex analytic question.

We formalize four positive formulations:
1. `AlgGeneral`: for every connected linear algebraic group `G` acting birationally on a complete
   variety `X` over `ℂ`, there exists a (not necessarily complete) variety `Y` with a regular
   `G`-action and a regular `G`-equivariant birational morphism `φ : Y → X`.
2. `AlgGmComplete`: for `G = 𝔾_m` acting birationally on a complete variety `X` over `ℂ`, there
   exists a complete variety `Y` with a regular `𝔾_m`-action and a regular `𝔾_m`-equivariant
   birational morphism `φ : Y → X`.
3. `AnalyticGeneral`: for every connected complex linear Lie group `G` acting bimeromorphically on
   a compact connected complex manifold `X`, there exists a (not necessarily compact) connected
   complex manifold `Y` with a holomorphic `G`-action and a holomorphic `G`-equivariant
   bimeromorphic map `φ : Y → X`.
4. `AnalyticGmCompact`: for `G = ℂˣ` acting bimeromorphically on a compact connected complex
   manifold `X`, there exists a compact connected complex manifold `Y` with a holomorphic
   `ℂˣ`-action and a holomorphic `ℂˣ`-equivariant bimeromorphic map `φ : Y → X`.
-/

namespace OMA.S_mo_327215

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped Manifold ContDiff

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev S₀ : Scheme.{0} := Spec (.of ℂ)

/-- The multiplicative group scheme `𝔾_m = Spec ℂ[t, t⁻¹]` over `Spec ℂ`. -/
noncomputable abbrev Gm : Over S₀ :=
  (Spec (.of (LaurentPolynomial ℂ))).asOver S₀

/-- A regular action of a group scheme `G` over `Spec ℂ` on a `Spec ℂ`-scheme `Y`. -/
structure RegularAction (G : Over S₀) [GrpObj G] (Y : Scheme.{0}) [Y.Over S₀] where
  /-- The action morphism `G ×_{Spec ℂ} Y ⟶ Y` over `Spec ℂ`. -/
  act : G ⊗ Y.asOver S₀ ⟶ Y.asOver S₀
  /-- Identity axiom `(e × id_Y) ≫ act = λ_Y`. -/
  one_act : (η[G] ▷ Y.asOver S₀) ≫ act = (λ_ (Y.asOver S₀)).hom
  /-- Associativity axiom `(μ × id_Y) ≫ act = α ≫ (id_G × act) ≫ act`. -/
  mul_act : (μ[G] ▷ Y.asOver S₀) ≫ act =
    (α_ G G (Y.asOver S₀)).hom ≫ (G ◁ act) ≫ act

/-- A birational action of a group scheme `G` over `Spec ℂ` on a `Spec ℂ`-scheme `X`. -/
structure BirationalAction (G : Over S₀) [GrpObj G] (X : Scheme.{0}) [X.Over S₀] where
  /-- The rational action map `G ×_{Spec ℂ} X ⤏ X`. -/
  act : ((G ⊗ X.asOver S₀).left).PartialMap X
  /-- Compatibility of `act` with the structure morphisms to `Spec ℂ`. -/
  act_over : act.hom ≫ (X ↘ S₀) = act.domain.ι ≫ (G ⊗ X.asOver S₀).hom
  /-- Dense open subscheme of `X` on which the identity law holds. -/
  idDom : X.Opens
  dense_idDom : Dense (idDom : Set X)
  /-- Factorization of `(e, id)` on `idDom` through `act.domain`. -/
  idLift : idDom.toScheme ⟶ act.domain.toScheme
  idLift_spec : idLift ≫ act.domain.ι =
    idDom.ι ≫ ((λ_ (X.asOver S₀)).inv ≫ (η[G] ▷ X.asOver S₀)).left
  one_act : idLift ≫ act.hom = idDom.ι
  /-- Dense open subscheme of `G × G × X` on which associativity holds. -/
  assocDom : ((G ⊗ (G ⊗ X.asOver S₀)).left).Opens
  dense_assocDom : Dense (assocDom : Set (G ⊗ (G ⊗ X.asOver S₀)).left)
  assocLiftLhs : assocDom.toScheme ⟶ act.domain.toScheme
  assocLiftLhs_spec : assocLiftLhs ≫ act.domain.ι =
    assocDom.ι ≫ ((α_ G G (X.asOver S₀)).inv ≫ (μ[G] ▷ X.asOver S₀)).left
  assocLiftMid : assocDom.toScheme ⟶ act.domain.toScheme
  assocLiftMid_spec : assocLiftMid ≫ act.domain.ι =
    assocDom.ι ≫ (snd G (G ⊗ X.asOver S₀)).left
  assocLiftRhs : assocDom.toScheme ⟶ act.domain.toScheme
  assocLiftRhs_fst : assocLiftRhs ≫ act.domain.ι ≫ (fst G (X.asOver S₀)).left =
    assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left
  assocLiftRhs_snd : assocLiftRhs ≫ act.domain.ι ≫ (snd G (X.asOver S₀)).left =
    assocLiftMid ≫ act.hom
  mul_act : assocLiftLhs ≫ act.hom = assocLiftRhs ≫ act.hom
  /-- Birationality: the shear map `(g, x) ↦ (g, g · x)` is a partial isomorphism. -/
  shear : ((G ⊗ X.asOver S₀).left).PartialIso (G ⊗ X.asOver S₀).left
  shear_source : shear.source = act.domain
  shear_fst : shear.iso.hom ≫ shear.target.ι ≫ (fst G (X.asOver S₀)).left =
    shear.source.ι ≫ (fst G (X.asOver S₀)).left
  shear_snd : shear.iso.hom ≫ shear.target.ι ≫ (snd G (X.asOver S₀)).left =
    ((G ⊗ X.asOver S₀).left.isoOfEq shear_source).hom ≫ act.hom

/-- A regular `G`-equivariant birational morphism `φ : Y ⟶ X` over `Spec ℂ`. -/
structure EquivariantBirationalMorphism (G : Over S₀) [GrpObj G]
    {Y X : Scheme.{0}} [Y.Over S₀] [X.Over S₀]
    (rY : RegularAction G Y) (bX : BirationalAction G X) where
  /-- The underlying regular morphism `φ : Y ⟶ X` over `Spec ℂ`. -/
  hom : Y.asOver S₀ ⟶ X.asOver S₀
  /-- `φ` restricts to an isomorphism between dense open subschemes of `Y` and `X`. -/
  birat : Y.PartialIso X
  birat_eq : birat.iso.hom ≫ birat.target.ι = birat.source.ι ≫ hom.left
  /-- Dense open subscheme of `G × Y` on which `φ` is `G`-equivariant. -/
  equivDom : ((G ⊗ Y.asOver S₀).left).Opens
  dense_equivDom : Dense (equivDom : Set (G ⊗ Y.asOver S₀).left)
  equivLift : equivDom.toScheme ⟶ bX.act.domain.toScheme
  equivLift_spec : equivLift ≫ bX.act.domain.ι = equivDom.ι ≫ (G ◁ hom).left
  equivariant : equivDom.ι ≫ rY.act.left ≫ hom.left = equivLift ≫ bX.act.hom

/-- Algebraic question (general connected linear algebraic group `G`, arbitrary variety `Y`). -/
def AlgGeneral : Prop :=
  ∀ (G : Over S₀) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom] [IsIntegral G.left]
    (X : Scheme.{0}) [X.Over S₀] [IsIntegral X] [IsProper (X ↘ S₀)]
    (bX : BirationalAction G X),
    ∃ (Y : Scheme.{0}) (_ : Y.Over S₀) (_ : IsIntegral Y) (_ : IsSeparated (Y ↘ S₀))
      (_ : LocallyOfFiniteType (Y ↘ S₀)) (_ : QuasiCompact (Y ↘ S₀))
      (rY : RegularAction G Y),
      Nonempty (EquivariantBirationalMorphism G rY bX)

/-- Algebraic question for `G = 𝔾_m` with complete variety `Y`. -/
def AlgGmComplete : Prop :=
  ∀ (X : Scheme.{0}) [X.Over S₀] [IsIntegral X] [IsProper (X ↘ S₀)]
    (bX : BirationalAction Gm X),
    ∃ (Y : Scheme.{0}) (_ : Y.Over S₀) (_ : IsIntegral Y) (_ : IsProper (Y ↘ S₀))
      (rY : RegularAction Gm Y),
      Nonempty (EquivariantBirationalMorphism Gm rY bX)

/-- A holomorphic bimeromorphic action of a complex Lie group `G` on a complex manifold `X`. -/
structure AnalyticBimeromorphicAction
    {E G FX X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup FX] [NormedSpace ℂ FX]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [TopologicalSpace X] [ChartedSpace FX X] where
  domain : Set (G × X)
  isOpen_domain : IsOpen domain
  dense_domain : Dense domain
  act : G × X → X
  contMDiffOn_act :
    ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, FX)) 𝓘(ℂ, FX) ∞ act domain
  idDom : Set X
  isOpen_idDom : IsOpen idDom
  dense_idDom : Dense idDom
  idDom_subset : ∀ x ∈ idDom, ((1 : G), x) ∈ domain
  one_act : ∀ x ∈ idDom, act (1, x) = x
  assocDom : Set (G × G × X)
  isOpen_assocDom : IsOpen assocDom
  dense_assocDom : Dense assocDom
  assoc_mem_lhs : ∀ p ∈ assocDom, (p.1 * p.2.1, p.2.2) ∈ domain
  assoc_mem_mid : ∀ p ∈ assocDom, (p.2.1, p.2.2) ∈ domain
  assoc_mem_rhs : ∀ p ∈ assocDom, (p.1, act (p.2.1, p.2.2)) ∈ domain
  mul_act : ∀ p ∈ assocDom, act (p.1 * p.2.1, p.2.2) = act (p.1, act (p.2.1, p.2.2))
  invDomain : Set (G × X)
  isOpen_invDomain : IsOpen invDomain
  dense_invDomain : Dense invDomain
  shear_mapsTo : Set.MapsTo (fun p : G × X => (p.1, act p)) domain invDomain
  inv_mapsTo : Set.MapsTo (fun p : G × X => (p.1, act (p.1⁻¹, p.2))) invDomain domain
  shear_leftInv : ∀ p ∈ domain, act (p.1⁻¹, act p) = p.2
  shear_rightInv : ∀ p ∈ invDomain, act (p.1, act (p.1⁻¹, p.2)) = p.2

/-- A holomorphic `G`-equivariant bimeromorphic map `φ : Y → X` between complex manifolds. -/
structure AnalyticEquivariantBimeromorphicMap
    {E G FY Y FX X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup FY] [NormedSpace ℂ FY]
    [NormedAddCommGroup FX] [NormedSpace ℂ FX]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [TopologicalSpace Y] [ChartedSpace FY Y]
    [TopologicalSpace X] [ChartedSpace FX X]
    [MulAction G Y]
    (bX : AnalyticBimeromorphicAction (E := E) (G := G) (FX := FX) (X := X)) where
  toFun : Y → X
  contMDiff_toFun : ContMDiff 𝓘(ℂ, FY) 𝓘(ℂ, FX) ∞ toFun
  src : Set Y
  isOpen_src : IsOpen src
  dense_src : Dense src
  tgt : Set X
  isOpen_tgt : IsOpen tgt
  dense_tgt : Dense tgt
  invFun : X → Y
  contMDiffOn_invFun : ContMDiffOn 𝓘(ℂ, FX) 𝓘(ℂ, FY) ∞ invFun tgt
  mapsTo_src : Set.MapsTo toFun src tgt
  mapsTo_tgt : Set.MapsTo invFun tgt src
  leftInvOn : ∀ y ∈ src, invFun (toFun y) = y
  rightInvOn : ∀ x ∈ tgt, toFun (invFun x) = x
  equivDom : Set (G × Y)
  isOpen_equivDom : IsOpen equivDom
  dense_equivDom : Dense equivDom
  equivDom_mapsTo : ∀ p ∈ equivDom, (p.1, toFun p.2) ∈ bX.domain
  equivariant : ∀ p ∈ equivDom, toFun (p.1 • p.2) = bX.act (p.1, toFun p.2)

/-- Complex analytic question (general connected complex linear Lie group `G`, arbitrary `Y`). -/
def AnalyticGeneral : Prop :=
  ∀ (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (_ : ∃ (k : ℕ) (ρ : G →* (Matrix (Fin k) (Fin k) ℂ)ˣ),
      Function.Injective ρ ∧ Continuous ρ)
    (FX X : Type) [NormedAddCommGroup FX] [NormedSpace ℂ FX] [FiniteDimensional ℂ FX]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace FX X] [IsManifold 𝓘(ℂ, FX) ∞ X]
    (bX : AnalyticBimeromorphicAction (E := E) (G := G) (FX := FX) (X := X)),
    ∃ (FY Y : Type) (_ : NormedAddCommGroup FY) (_ : NormedSpace ℂ FY)
      (_ : FiniteDimensional ℂ FY) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace FY Y) (_ : IsManifold 𝓘(ℂ, FY) ∞ Y)
      (_ : MulAction G Y),
      ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, FY)) 𝓘(ℂ, FY) ∞ (fun p : G × Y => p.1 • p.2) ∧
      Nonempty (AnalyticEquivariantBimeromorphicMap
        (E := E) (G := G) (FY := FY) (Y := Y) (FX := FX) (X := X) bX)

/-- Complex analytic question for `G = ℂˣ` with compact complex manifold `Y`. -/
def AnalyticGmCompact : Prop :=
  ∀ (FX X : Type) [NormedAddCommGroup FX] [NormedSpace ℂ FX] [FiniteDimensional ℂ FX]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace FX X] [IsManifold 𝓘(ℂ, FX) ∞ X]
    (bX : AnalyticBimeromorphicAction (E := ℂ) (G := ℂˣ) (FX := FX) (X := X)),
    ∃ (FY Y : Type) (_ : NormedAddCommGroup FY) (_ : NormedSpace ℂ FY)
      (_ : FiniteDimensional ℂ FY) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace FY Y)
      (_ : IsManifold 𝓘(ℂ, FY) ∞ Y) (_ : MulAction ℂˣ Y),
      ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, FY)) 𝓘(ℂ, FY) ∞ (fun p : ℂˣ × Y => p.1 • p.2) ∧
      Nonempty (AnalyticEquivariantBimeromorphicMap
        (E := ℂ) (G := ℂˣ) (FY := FY) (Y := Y) (FX := FX) (X := X) bX)

/-- Main statement: at least one of the four equivariant regularization assertions holds.
Refuting this statement refutes all four assertions simultaneously. -/
theorem main :
    AlgGeneral ∨ AlgGmComplete ∨ AnalyticGeneral ∨ AnalyticGmCompact := by
  sorry

end OMA.S_mo_327215
