import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# MathOverflow 442763: When a stack quotient coincides with GIT quotient?

Let `G` be a reductive algebraic group over `ℂ`, and let `H = H_r ⋉ H_u` be a closed subgroup
of `G`, where `H_u` is unipotent and `H_r` is reductive. Assume that the homogeneous space
`H \ G` is open in its affine closure `Spec(ℂ[G]^H)` (and even that `H \ G` is a spherical
`G`-variety). Is it true that `Spec(ℂ[G]^H) ≃ [H_r \ Spec(ℂ[G]^{H_u})]`, or more weakly that
the quotient stack `[H_r \ Spec(ℂ[G]^{H_u})]` is representable by an affine scheme over `ℂ`?

Source: https://mathoverflow.net/questions/442763
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace OMA.S_mo_442763

/-- An affine algebraic group over `ℂ`, represented by its reduced finitely generated commutative
coordinate `ℂ`-Hopf algebra `ℂ[G]`. Over `ℂ` every such group scheme is smooth. -/
structure AffineAlgGroup where
  Coord : Type
  [commRing : CommRing Coord]
  [hopfAlgebra : HopfAlgebra ℂ Coord]
  [finiteType : Algebra.FiniteType ℂ Coord]
  [isReduced : IsReduced Coord]

instance instCommRingCoord (G : AffineAlgGroup) : CommRing G.Coord := G.commRing
instance instHopfAlgebraCoord (G : AffineAlgGroup) : HopfAlgebra ℂ G.Coord := G.hopfAlgebra
instance instFiniteTypeCoord (G : AffineAlgGroup) : Algebra.FiniteType ℂ G.Coord := G.finiteType
instance instIsReducedCoord (G : AffineAlgGroup) : IsReduced G.Coord := G.isReduced

/-- The base scheme `Spec ℂ`. -/
noncomputable def specC : Scheme.{0} :=
  Spec (CommRingCat.of ℂ)

/-- An affine `ℂ`-scheme `Spec A` viewed as a scheme over `Spec ℂ`. -/
noncomputable def overSpec (A : Type) [CommRing A] [Algebra ℂ A] : Over specC :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

/-- The underlying `ℂ`-scheme `Spec ℂ[G]` of an affine algebraic group `G`. -/
noncomputable def AffineAlgGroup.scheme (G : AffineAlgGroup) : Scheme.{0} :=
  Spec (CommRingCat.of G.Coord)

/-- The underlying scheme over `Spec ℂ` of an affine algebraic group `G`. -/
noncomputable def AffineAlgGroup.over (G : AffineAlgGroup) : Over specC :=
  overSpec G.Coord

/-- `R`-valued points `G(R) = Hom_{ℂ-alg}(ℂ[G], R)` of an affine algebraic group `G`. -/
abbrev AffineAlgGroup.Point (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R] : Type :=
  G.Coord →ₐ[ℂ] R

/-- Identity point `1 ∈ G(R)`, induced by the counit `ε : ℂ[G] → ℂ`. -/
noncomputable def AffineAlgGroup.onePoint (G : AffineAlgGroup)
    (R : Type) [CommRing R] [Algebra ℂ R] : G.Point R :=
  (Algebra.ofId ℂ R).comp (Bialgebra.counitAlgHom ℂ G.Coord)

/-- Group multiplication on `G(R)`, induced by comultiplication `Δ : ℂ[G] → ℂ[G] ⊗_ℂ ℂ[G]`. -/
noncomputable def AffineAlgGroup.mulPoint (G : AffineAlgGroup)
    {R : Type} [CommRing R] [Algebra ℂ R] (g₁ g₂ : G.Point R) : G.Point R :=
  (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)).comp
    (Bialgebra.comulAlgHom ℂ G.Coord)

/-- Functorial pushforward `G₁(R) → G₂(R)` along a bialgebra map `ℂ[G₂] → ℂ[G₁]`. -/
def mapPoint {G₁ G₂ : AffineAlgGroup} (φ : BialgHom ℂ G₂.Coord G₁.Coord)
    (R : Type) [CommRing R] [Algebra ℂ R] (g : G₁.Point R) : G₂.Point R :=
  g.comp φ.toAlgHom

/-- Connectedness of a smooth affine algebraic group `G` over `ℂ`: `ℂ[G]` is an integral domain. -/
def AffineAlgGroup.IsConnected (G : AffineAlgGroup) : Prop :=
  IsDomain G.Coord

/-- Triviality `G ≅ Spec ℂ`: the structure map `ℂ → ℂ[G]` is surjective (hence an isomorphism). -/
def AffineAlgGroup.IsTrivial (G : AffineAlgGroup) : Prop :=
  Function.Surjective (algebraMap ℂ G.Coord)

/-- Commutativity of `G`: the coordinate Hopf algebra `ℂ[G]` is cocommutative. -/
def AffineAlgGroup.IsCommutative (G : AffineAlgGroup) : Prop :=
  ∀ a : G.Coord,
    TensorProduct.comm ℂ G.Coord G.Coord (Coalgebra.comul (R := ℂ) a) =
      Coalgebra.comul (R := ℂ) a

/-- A closed algebraic subgroup `H ≤ G`, given by a surjective bialgebra map `ℂ[G] ↠ ℂ[H]`. -/
structure ClosedSubgroup (G : AffineAlgGroup) where
  grp : AffineAlgGroup
  res : BialgHom ℂ G.Coord grp.Coord
  res_surjective : Function.Surjective res

/-- Inclusion `H(R) ↪ G(R)` on `R`-points. -/
def ClosedSubgroup.incl {G : AffineAlgGroup} (H : ClosedSubgroup G)
    (R : Type) [CommRing R] [Algebra ℂ R] : H.grp.Point R → G.Point R :=
  mapPoint H.res R

/-- Scheme-theoretic containment `K ≤ H` of closed subgroups of `G`. -/
def ClosedSubgroup.Le {G : AffineAlgGroup} (K H : ClosedSubgroup G) : Prop :=
  ∃ q : BialgHom ℂ H.grp.Coord K.grp.Coord, q.comp H.res = K.res

/-- Normality `N ◁ G` of a closed subgroup scheme: `N(R)` is normal in `G(R)` for every
commutative `ℂ`-algebra `R`. -/
def ClosedSubgroup.IsNormal {G : AffineAlgGroup} (N : ClosedSubgroup G) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : G.Point R) (n : N.grp.Point R),
    ∃ n' : N.grp.Point R, G.mulPoint g (N.incl R n) = G.mulPoint (N.incl R n') g

/-- A right `ℂ[G]`-comodule structure (rational linear representation of `G`) on a `ℂ`-module. -/
structure RightComodule (G : AffineAlgGroup) (V : Type) [AddCommGroup V] [Module ℂ V] where
  coact : V →ₗ[ℂ] V ⊗[ℂ] G.Coord
  counit_coact : ∀ v : V,
    TensorProduct.rid ℂ V ((Coalgebra.counit (R := ℂ) (A := G.Coord)).lTensor V (coact v)) = v
  coassoc : ∀ v : V,
    TensorProduct.assoc ℂ V G.Coord G.Coord (coact.rTensor G.Coord (coact v)) =
      (Coalgebra.comul (R := ℂ) (A := G.Coord)).lTensor V (coact v)

/-- An affine algebraic group `U` is unipotent if every nonzero finite-dimensional rational
representation of `U` admits a nonzero `U`-fixed vector. -/
def AffineAlgGroup.IsUnipotent (U : AffineAlgGroup) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
    (ρ : RightComodule U V),
    ∃ v : V, v ≠ 0 ∧ ρ.coact v = v ⊗ₜ[ℂ] (1 : U.Coord)

/-- A connected smooth affine algebraic group `G` over `ℂ` is reductive if its unipotent radical
is trivial, i.e., every connected normal unipotent closed subgroup of `G` is trivial. -/
def AffineAlgGroup.IsReductive (G : AffineAlgGroup) : Prop :=
  G.IsConnected ∧
    ∀ N : ClosedSubgroup G, N.IsNormal → N.grp.IsConnected → N.grp.IsUnipotent → N.grp.IsTrivial

/-- Semidirect product decomposition `H = H_r ⋉ H_u` of closed subgroups of `G`: `H_r, H_u ≤ H`,
`H_u ◁ H`, and multiplication `H_r ×_ℂ H_u → H` is an isomorphism of `ℂ`-schemes. -/
def IsSemidirectSubgroup {G : AffineAlgGroup} (H Hr Hu : ClosedSubgroup G) : Prop :=
  ∃ (qr : BialgHom ℂ H.grp.Coord Hr.grp.Coord) (qu : BialgHom ℂ H.grp.Coord Hu.grp.Coord)
    (hu : Function.Surjective qu),
    Function.Surjective qr ∧
    qr.comp H.res = Hr.res ∧
    qu.comp H.res = Hu.res ∧
    (ClosedSubgroup.mk Hu.grp qu hu).IsNormal ∧
    ∀ (R : Type) [CommRing R] [Algebra ℂ R],
      Function.Bijective (fun p : Hr.grp.Point R × Hu.grp.Point R =>
        H.grp.mulPoint (mapPoint qr R p.1) (mapPoint qu R p.2))

/-- Solvability of an affine algebraic group over `ℂ`: existence of a finite normal series with
commutative algebraic group quotients. -/
inductive IsSolvable : AffineAlgGroup → Prop
  | trivial (G : AffineAlgGroup) : G.IsTrivial → IsSolvable G
  | ext {G : AffineAlgGroup} (N : ClosedSubgroup G) (Q : AffineAlgGroup)
      (p : BialgHom ℂ Q.Coord G.Coord) :
      N.IsNormal → Q.IsCommutative → Function.Injective p →
      (∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : G.Point R),
        mapPoint p R g = Q.onePoint R ↔ ∃ n : N.grp.Point R, N.incl R n = g) →
      IsSolvable N.grp → IsSolvable G

/-- A Borel subgroup `B ≤ G` is a maximal connected solvable closed algebraic subgroup of `G`. -/
def IsBorelSubgroup {G : AffineAlgGroup} (B : ClosedSubgroup G) : Prop :=
  B.grp.IsConnected ∧ IsSolvable B.grp ∧
    ∀ P : ClosedSubgroup G, P.grp.IsConnected → IsSolvable P.grp → B.Le P → P.Le B

/-- The closed point of `Spec ℂ[G]` corresponding to `g ∈ G(ℂ)`. -/
def specClosedPoint {G : AffineAlgGroup} (g : G.Point ℂ) : G.scheme :=
  ⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime g.toRingHom⟩

/-- The homogeneous right `G`-variety `H \ G` is spherical if some Borel subgroup `B ≤ G` has an
open orbit on `H \ G`, equivalently some double coset `H g₀ B` is Zariski-open in `G`. -/
def IsSphericalRightQuotient {G : AffineAlgGroup} (H : ClosedSubgroup G) : Prop :=
  ∃ (B : ClosedSubgroup G) (W : G.scheme.Opens) (g₀ : G.Point ℂ),
    IsBorelSubgroup B ∧
    ∀ g : G.Point ℂ,
      specClosedPoint g ∈ W ↔
        ∃ (h : H.grp.Point ℂ) (b : B.grp.Point ℂ),
          g = G.mulPoint (G.mulPoint (H.incl ℂ h) g₀) (B.incl ℂ b)

/-- Left `ℂ[H]`-coaction on `ℂ[G]` induced by left multiplication `H ×_ℂ G → G`. -/
noncomputable def leftCoact {G : AffineAlgGroup} (H : ClosedSubgroup G) :
    G.Coord →ₐ[ℂ] H.grp.Coord ⊗[ℂ] G.Coord :=
  (Algebra.TensorProduct.map H.res.toAlgHom (AlgHom.id ℂ G.Coord)).comp
    (Bialgebra.comulAlgHom ℂ G.Coord)

/-- Subalgebra `ℂ[G]^H` of regular functions on `G` invariant under left multiplication by `H`. -/
noncomputable def leftInvariants {G : AffineAlgGroup} (H : ClosedSubgroup G) :
    Subalgebra ℂ G.Coord :=
  AlgHom.equalizer (leftCoact H) Algebra.TensorProduct.includeRight

/-- The affine closure `Spec(ℂ[G]^H)` of `H \ G` as a scheme over `Spec ℂ`. -/
noncomputable def affineClosureOver {G : AffineAlgGroup} (H : ClosedSubgroup G) : Over specC :=
  overSpec (leftInvariants H)

/-- The canonical morphism `G → Spec(ℂ[G]^H)` over `Spec ℂ` induced by `ℂ[G]^H ↪ ℂ[G]`. -/
noncomputable def toAffineClosureOver {G : AffineAlgGroup} (H : ClosedSubgroup G) :
    G.over ⟶ affineClosureOver H :=
  Over.homMk (Spec.map (CommRingCat.ofHom (leftInvariants H).val.toRingHom))
    (Spec.map_comp _ _).symm

/-- Global sections `ℂ`-algebra `Γ(S, 𝒪_S)` of a scheme `S` over `Spec ℂ`. -/
noncomputable def overAlg (S : Over specC) : CommAlgCat.{0} ℂ :=
  ((algΓ (CommRingCat.of ℂ)).obj S).unop

/-- Pullback `Γ(S, 𝒪_S) →ₐ[ℂ] Γ(S', 𝒪_{S'})` along a `Spec ℂ`-morphism `u : S' ⟶ S`. -/
noncomputable def overAlgMap {S' S : Over specC} (u : S' ⟶ S) : overAlg S →ₐ[ℂ] overAlg S' :=
  ((algΓ (CommRingCat.of ℂ)).map u).unop.hom

/-- Canonical map `(S ⟶ Spec A) → (A →ₐ[ℂ] Γ(S, 𝒪_S))` for `S` over `Spec ℂ`. -/
noncomputable def overSpecToAlgHom {A : Type} [CommRing A] [Algebra ℂ A] {S : Over specC}
    (x : S ⟶ overSpec A) : A →ₐ[ℂ] overAlg S where
  toRingHom := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ x.left.appTop).hom
  commutes' c :=
    ConcreteCategory.congr_hom
      ((Category.assoc (CommRingCat.ofHom (algebraMap ℂ A))
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv x.left.appTop).symm.trans
        ((congrArg (· ≫ x.left.appTop)
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A)))).trans
          ((Category.assoc (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
              (overSpec A).hom.appTop x.left.appTop).trans
            (congrArg ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ ·)
              ((Scheme.Hom.comp_appTop x.left (overSpec A).hom).symm.trans
                (congrArg Scheme.Hom.appTop (Over.w x))))))) c

/-- A left group-scheme action of `K` on a `Spec ℂ`-scheme `X`, expressed via its functor of
points `K(S) × X(S) → X(S)` natural in `S : Over (Spec ℂ)`. -/
structure SchemeLeftAction (K : AffineAlgGroup) (X : Over specC) where
  act : ∀ S : Over specC, K.Point (overAlg S) → (S ⟶ X) → (S ⟶ X)
  one_act : ∀ (S : Over specC) (x : S ⟶ X), act S (K.onePoint (overAlg S)) x = x
  mul_act : ∀ (S : Over specC) (k₁ k₂ : K.Point (overAlg S)) (x : S ⟶ X),
    act S (K.mulPoint k₁ k₂) x = act S k₁ (act S k₂ x)
  natural : ∀ {S' S : Over specC} (u : S' ⟶ S) (k : K.Point (overAlg S)) (x : S ⟶ X),
    u ≫ act S k x = act S' ((overAlgMap u).comp k) (u ≫ x)

/-- `K`-equivariance of a morphism `f : X ⟶ Y` over `Spec ℂ`. -/
def IsEquivariant {K : AffineAlgGroup} {X Y : Over specC}
    (αX : SchemeLeftAction K X) (αY : SchemeLeftAction K Y) (f : X ⟶ Y) : Prop :=
  ∀ (S : Over specC) (k : K.Point (overAlg S)) (x : S ⟶ X),
    αX.act S k x ≫ f = αY.act S k (x ≫ f)

/-- Predicate stating that `β` is the left multiplication action of `H ≤ G` on `G`. -/
def IsLeftMulAction {G : AffineAlgGroup} (H : ClosedSubgroup G)
    (β : SchemeLeftAction H.grp G.over) : Prop :=
  ∀ (S : Over specC) (k : H.grp.Point (overAlg S)) (x : S ⟶ G.over),
    overSpecToAlgHom (β.act S k x) =
      G.mulPoint (H.incl (overAlg S) k) (overSpecToAlgHom x)

/-- Predicate stating that `α` is the induced left action of `H_r` on `Spec(ℂ[G]^{H_u})`, i.e.,
`G → Spec(ℂ[G]^{H_u})` is `H_r`-equivariant for left multiplication by `H_r` on `G`. -/
def IsInducedLeftAction {G : AffineAlgGroup} (Hr Hu : ClosedSubgroup G)
    (α : SchemeLeftAction Hr.grp (affineClosureOver Hu)) : Prop :=
  ∃ β : SchemeLeftAction Hr.grp G.over,
    IsLeftMulAction Hr β ∧ IsEquivariant β α (toAffineClosureOver Hu)

/-- An fppf left `K`-torsor `p : P ⟶ T` over `Spec ℂ`: `p` is flat, locally of finite
presentation, surjective, and `K`-invariant, and the shear map `K ×_ℂ P → P ×_T P` is an
isomorphism. -/
structure IsFppfTorsor (K : AffineAlgGroup) {P T : Over specC}
    (αP : SchemeLeftAction K P) (p : P ⟶ T) : Prop where
  flat : Flat p.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation p.left
  surjective : Surjective p.left
  invariant : ∀ (S : Over specC) (k : K.Point (overAlg S)) (x : S ⟶ P),
    αP.act S k x ≫ p = x ≫ p
  shear_bijective : ∀ S : Over specC,
    Function.Bijective (fun kx : K.Point (overAlg S) × (S ⟶ P) =>
      (⟨(αP.act S kx.1 kx.2, kx.2), invariant S kx.1 kx.2⟩ :
        {xx : (S ⟶ P) × (S ⟶ P) // xx.1 ≫ p = xx.2 ≫ p}))

/-- The quotient `H \ G` is open in its affine closure `Spec(ℂ[G]^H)`: `G → Spec(ℂ[G]^H)`
factors as an fppf left `H`-torsor `q : G → U` followed by an open immersion `U ↪ Spec(ℂ[G]^H)`. -/
def IsQuotientOpenInAffineClosure {G : AffineAlgGroup} (H : ClosedSubgroup G) : Prop :=
  ∃ (U : Over specC) (j : U ⟶ affineClosureOver H) (q : G.over ⟶ U)
    (β : SchemeLeftAction H.grp G.over),
    IsOpenImmersion j.left ∧
    IsLeftMulAction H β ∧
    q ≫ j = toAffineClosureOver H ∧
    IsFppfTorsor H.grp β q

/-- Objects of the fiber groupoid `[K \ X](T)` of the fppf quotient stack `[K \ X]` over a
`Spec ℂ`-scheme `T`: fppf left `K`-torsors `P → T` with a `K`-equivariant morphism `P → X`. -/
structure QuotientStackFiber (K : AffineAlgGroup) (X : Over specC)
    (α : SchemeLeftAction K X) (T : Over specC) where
  P : Over specC
  actP : SchemeLeftAction K P
  p : P ⟶ T
  torsor : IsFppfTorsor K actP p
  f : P ⟶ X
  equivariant : IsEquivariant actP α f

/-- Morphisms in the fiber groupoid `[K \ X](T)`: `K`-equivariant isomorphisms `P₁ ≅ P₂` over
`T` compatible with the morphisms to `X`. -/
def QuotientStackHom {K : AffineAlgGroup} {X : Over specC}
    {α : SchemeLeftAction K X} {T : Over specC}
    (E₁ E₂ : QuotientStackFiber K X α T) : Type :=
  {hom : E₁.P ⟶ E₂.P //
    IsIso hom ∧ hom ≫ E₂.p = E₁.p ∧ IsEquivariant E₁.actP E₂.actP hom ∧ hom ≫ E₂.f = E₁.f}

noncomputable instance instCategoryQuotientStackFiber (K : AffineAlgGroup) (X : Over specC)
    (α : SchemeLeftAction K X) (T : Over specC) :
    Category (QuotientStackFiber K X α T) where
  Hom := QuotientStackHom
  id E := ⟨𝟙 E.P, inferInstance, Category.id_comp E.p,
    fun S k x => (Category.comp_id _).trans (congrArg (E.actP.act S k) (Category.comp_id x).symm),
    Category.id_comp E.f⟩
  comp {_ _ E₃} φ ψ := ⟨φ.1 ≫ ψ.1,
    letI := φ.2.1; letI := ψ.2.1; inferInstance,
    (Category.assoc φ.1 ψ.1 E₃.p).trans ((congrArg (φ.1 ≫ ·) ψ.2.2.1).trans φ.2.2.1),
    fun S k x =>
      (Category.assoc _ φ.1 ψ.1).symm.trans
        ((congrArg (· ≫ ψ.1) (φ.2.2.2.1 S k x)).trans
          ((ψ.2.2.2.1 S k (x ≫ φ.1)).trans
            (congrArg (E₃.actP.act S k) (Category.assoc x φ.1 ψ.1)))),
    (Category.assoc φ.1 ψ.1 E₃.f).trans ((congrArg (φ.1 ≫ ·) ψ.2.2.2.2).trans φ.2.2.2.2)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Existence of a Cartesian morphism `E' → E` in `[K \ X]` lying over `u : T' ⟶ T`. -/
def HasCartesianLift {K : AffineAlgGroup} {X : Over specC} {α : SchemeLeftAction K X}
    {T' T : Over specC} (u : T' ⟶ T)
    (E' : QuotientStackFiber K X α T') (E : QuotientStackFiber K X α T) : Prop :=
  ∃ v : E'.P ⟶ E.P,
    IsEquivariant E'.actP E.actP v ∧
    IsPullback v.left E'.p.left E.p.left u.left ∧
    v ≫ E.f = E'.f

/-- The fppf quotient stack `[K \ X]` is representable by an affine scheme over `ℂ` if there
exists an affine `Spec ℂ`-scheme `Y` with fiberwise equivalences `[K \ X](T) ≌ Discrete(T ⟶ Y)`
compatible with pullback along all morphisms `u : T' ⟶ T`. -/
def IsQuotientStackAffine (K : AffineAlgGroup) (X : Over specC)
    (α : SchemeLeftAction K X) : Prop :=
  ∃ Y : Over specC, IsAffine Y.left ∧
    ∃ e : ∀ T : Over specC, QuotientStackFiber K X α T ≌ Discrete (T ⟶ Y),
      ∀ {T' T : Over specC} (u : T' ⟶ T)
        (E' : QuotientStackFiber K X α T') (E : QuotientStackFiber K X α T),
        HasCartesianLift u E' E →
        ((e T').functor.obj E').as = u ≫ ((e T).functor.obj E).as

theorem main :
    ∀ (G : AffineAlgGroup) (H Hr Hu : ClosedSubgroup G)
      (α : SchemeLeftAction Hr.grp (affineClosureOver Hu)),
      G.IsReductive →
      Hr.grp.IsReductive →
      Hu.grp.IsUnipotent →
      IsSemidirectSubgroup H Hr Hu →
      IsQuotientOpenInAffineClosure H →
      IsSphericalRightQuotient H →
      IsInducedLeftAction Hr Hu α →
      IsQuotientStackAffine Hr.grp (affineClosureOver Hu) α := by
  sorry

end OMA.S_mo_442763
