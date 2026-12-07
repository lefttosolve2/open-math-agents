import Mathlib

/-!
# Equivariant K-theory of a contractible variety

Source: https://mathoverflow.net/questions/485497

Let `X` be an affine algebraic variety over `ℂ`, and let `H` be an algebraic group over `ℂ`
acting algebraically on `X`. Assume there exists an algebraic action of `ℂˣ` (`𝔾_m`) on `X`
commuting with the action of `H` and contracting `X` to a single point. Let `π : X → pt` be
the projection to `Spec ℂ`. Is the pullback homomorphism `π* : K^H(pt) → K^H(X)` between the
complexified Grothendieck rings of `H`-equivariant vector bundles an isomorphism?

Conventions:
* By the coordinate-ring anti-equivalence over `ℂ`, an affine algebraic variety `X = Spec A`
  is represented by a finitely generated integral `ℂ`-algebra `A` (`[IsDomain A]`,
  `[Algebra.FiniteType ℂ A]`), and an affine algebraic group `H = Spec R` over `ℂ` by a
  reduced finitely generated commutative Hopf algebra `R` over `ℂ` (`AlgebraicGroupStruct R`).
  An algebraic left action `H × X → X` is a `ℂ`-algebra coaction `A →ₐ[ℂ] R ⊗[ℂ] A`.
* The multiplicative group `ℂˣ = 𝔾_m = Spec ℂ[T, T⁻¹]` is modeled by its coordinate Hopf
  algebra `AddMonoidAlgebra ℂ ℤ`. A `ℂˣ`-action on `X = Spec A` contracts `X` to a point
  `x₀ : A →ₐ[ℂ] ℂ` when either as `T → 0` or as `T → ∞` (via `T ↦ T⁻¹`) the action morphism
  `ℂˣ × X → X` extends to `𝔸¹ × X → X` (represented by `A →ₐ[ℂ] ℂ[T] ⊗[ℂ] A`) with fiber
  at `0` factoring through `x₀`.
* By Serre's theorem on affine schemes, an `H`-equivariant algebraic vector bundle on
  `X = Spec A` is a finitely generated projective `A`-module equipped with a compatible
  `R`-comodule coaction (`EquivVectorBundle`). The Grothendieck ring `K0` imposes the exact
  relations `[E] = [E'] + [E'']` for every `H`-equivariant short exact sequence
  `0 → E' → E → E'' → 0`, multiplication `[E] * [F] = [E ⊗_A F]`, and unit `1 = [𝒪_X]`.
  The complexified Grothendieck ring is `KH = ℂ ⊗[ℤ] K0`, and `IsPullbackHom` characterizes
  the `ℂ`-algebra pullback homomorphism `π* : K^H(pt) → K^H(X)` sending `1 ⊗ [V]` to
  `1 ⊗ [A ⊗_ℂ V]`.
-/

namespace OMA.S_mo_485497

open scoped TensorProduct

/-- Coordinate-ring Hopf algebra structure of an affine algebraic group `H = Spec R` over `ℂ`. -/
structure AlgebraicGroupStruct (R : Type) [CommRing R] [Algebra ℂ R] where
  comul : R →ₐ[ℂ] R ⊗[ℂ] R
  counit : R →ₐ[ℂ] ℂ
  antipode : R →ₐ[ℂ] R
  coassoc :
    ∀ r : R,
      Algebra.TensorProduct.map (AlgHom.id ℂ R) comul (comul r) =
        Algebra.TensorProduct.assoc ℂ ℂ ℂ R R R
          (Algebra.TensorProduct.map comul (AlgHom.id ℂ R) (comul r))
  left_counit :
    ∀ r : R,
      Algebra.TensorProduct.lid ℂ R
        (Algebra.TensorProduct.map counit (AlgHom.id ℂ R) (comul r)) = r
  right_counit :
    ∀ r : R,
      Algebra.TensorProduct.rid ℂ R R
        (Algebra.TensorProduct.map (AlgHom.id ℂ R) counit (comul r)) = r
  left_antipode :
    ∀ r : R,
      LinearMap.mul' ℂ R (TensorProduct.map antipode.toLinearMap LinearMap.id (comul r)) =
        algebraMap ℂ R (counit r)
  right_antipode :
    ∀ r : R,
      LinearMap.mul' ℂ R (TensorProduct.map LinearMap.id antipode.toLinearMap (comul r)) =
        algebraMap ℂ R (counit r)

/-- An algebraic left action `H × X → X` of `H = Spec R` on an affine `ℂ`-scheme `X = Spec A`,
expressed as a commutative `R`-comodule algebra coaction `A →ₐ[ℂ] R ⊗[ℂ] A`. -/
structure GroupCoaction {R : Type} [CommRing R] [Algebra ℂ R] (H : AlgebraicGroupStruct R)
    (A : Type) [CommRing A] [Algebra ℂ A] where
  coact : A →ₐ[ℂ] R ⊗[ℂ] A
  counit_coact :
    ∀ a : A,
      Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map H.counit (AlgHom.id ℂ A) (coact a)) = a
  coassoc_coact :
    ∀ a : A,
      Algebra.TensorProduct.map (AlgHom.id ℂ R) coact (coact a) =
        Algebra.TensorProduct.assoc ℂ ℂ ℂ R R A
          (Algebra.TensorProduct.map H.comul (AlgHom.id ℂ A) (coact a))

/-- The canonical trivial action of `H = Spec R` on the point `pt = Spec ℂ`. -/
noncomputable def pointCoaction {R : Type} [CommRing R] [Algebra ℂ R]
    (H : AlgebraicGroupStruct R) : GroupCoaction H ℂ where
  coact := Algebra.ofId ℂ (R ⊗[ℂ] ℂ)
  counit_coact z :=
    AlgHom.commutes
      ((Algebra.TensorProduct.lid ℂ ℂ).toAlgHom.comp
        (Algebra.TensorProduct.map H.counit (AlgHom.id ℂ ℂ))) z
  coassoc_coact z :=
    (AlgHom.commutes (Algebra.TensorProduct.map (AlgHom.id ℂ R) (Algebra.ofId ℂ (R ⊗[ℂ] ℂ)))
      z).trans
      (AlgHom.commutes
        ((Algebra.TensorProduct.assoc ℂ ℂ ℂ R R ℂ).toAlgHom.comp
          (Algebra.TensorProduct.map H.comul (AlgHom.id ℂ ℂ))) z).symm

/-- The coordinate ring `ℂ[T, T⁻¹]` of the multiplicative group `ℂˣ = 𝔾_m`. -/
abbrev GmCoord : Type := AddMonoidAlgebra ℂ ℤ

/-- Comultiplication `T^n ↦ T^n ⊗ T^n` on `ℂ[T, T⁻¹]`. -/
noncomputable def gmComul : GmCoord →ₐ[ℂ] GmCoord ⊗[ℂ] GmCoord :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ (GmCoord ⊗[ℂ] GmCoord))
    { toFun := fun n =>
        AddMonoidAlgebra.single n.toAdd 1 ⊗ₜ[ℂ] AddMonoidAlgebra.single n.toAdd 1
      map_one' := rfl
      map_mul' := fun m n =>
        (congrArg₂ (TensorProduct.tmul ℂ)
          ((congrArg (fun x : ℂ => AddMonoidAlgebra.single (m * n).toAdd x)
            (one_mul (1 : ℂ)).symm).trans
            (AddMonoidAlgebra.single_mul_single m.toAdd n.toAdd (1 : ℂ) 1).symm)
          ((congrArg (fun x : ℂ => AddMonoidAlgebra.single (m * n).toAdd x)
            (one_mul (1 : ℂ)).symm).trans
            (AddMonoidAlgebra.single_mul_single m.toAdd n.toAdd (1 : ℂ) 1).symm)).trans
          (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm }
    (fun _ _ => Commute.all _ _)

/-- Counit `T^n ↦ 1` on `ℂ[T, T⁻¹]` (evaluation at `1 ∈ ℂˣ`). -/
noncomputable def gmCounit : GmCoord →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ ℂ)
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul 1).symm }
    (fun _ _ => Commute.all _ _)

/-- Inclusion `ℂ[T] →ₐ[ℂ] ℂ[T, T⁻¹]` sending `T ↦ T` (embedding `ℂˣ ↪ 𝔸¹` near `0`). -/
noncomputable def polyToGmCoord : Polynomial ℂ →ₐ[ℂ] GmCoord :=
  Polynomial.aeval (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ))

/-- Inclusion `ℂ[T] →ₐ[ℂ] ℂ[T, T⁻¹]` sending `T ↦ T⁻¹` (embedding `ℂˣ ↪ 𝔸¹` near `∞`). -/
noncomputable def polyToGmCoordInv : Polynomial ℂ →ₐ[ℂ] GmCoord :=
  Polynomial.aeval (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ))

/-- Evaluation at `0 ∈ 𝔸¹`, `ℂ[T] →ₐ[ℂ] ℂ`. -/
noncomputable def polyEvalZero : Polynomial ℂ →ₐ[ℂ] ℂ :=
  Polynomial.aeval (0 : ℂ)

/-- An algebraic left action of `ℂˣ = 𝔾_m` on `X = Spec A` that commutes with `act` and
contracts `X` to a single closed point `basepoint : A →ₐ[ℂ] ℂ` (either as `T → 0` or as
`T → ∞`). -/
structure ContractingGmAction {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) where
  coact : A →ₐ[ℂ] GmCoord ⊗[ℂ] A
  counit_coact :
    ∀ a : A,
      Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map gmCounit (AlgHom.id ℂ A) (coact a)) = a
  coassoc_coact :
    ∀ a : A,
      Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) coact (coact a) =
        Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord A
          (Algebra.TensorProduct.map gmComul (AlgHom.id ℂ A) (coact a))
  commutes :
    ∀ a : A,
      Algebra.TensorProduct.map (AlgHom.id ℂ R) coact (act.coact a) =
        Algebra.TensorProduct.assoc ℂ ℂ ℂ R GmCoord A
          (Algebra.TensorProduct.map (Algebra.TensorProduct.comm ℂ GmCoord R).toAlgHom
            (AlgHom.id ℂ A)
            ((Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord R A).symm
              (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) act.coact (coact a))))
  basepoint : A →ₐ[ℂ] ℂ
  contractExt : A →ₐ[ℂ] Polynomial ℂ ⊗[ℂ] A
  restrict_eq :
    (∀ a : A,
      Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ A) (contractExt a) = coact a) ∨
    (∀ a : A,
      Algebra.TensorProduct.map polyToGmCoordInv (AlgHom.id ℂ A) (contractExt a) = coact a)
  at_zero :
    ∀ a : A,
      Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map polyEvalZero (AlgHom.id ℂ A) (contractExt a)) =
          algebraMap ℂ A (basepoint a)

/-- Scalar-multiplication map `(R ⊗[ℂ] A) ⊗[ℂ] (R ⊗[ℂ] M) →ₗ[ℂ] R ⊗[ℂ] M` sending
`(r ⊗ a) ⊗ (s ⊗ m)` to `(r * s) ⊗ (a • m)`. -/
noncomputable def tensorScalarAction (R A M : Type) [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M] [Module A M]
    [IsScalarTower ℂ A M] : ((R ⊗[ℂ] A) ⊗[ℂ] (R ⊗[ℂ] M)) →ₗ[ℂ] R ⊗[ℂ] M :=
  (TensorProduct.map (LinearMap.mul' ℂ R)
    (TensorProduct.lift (Algebra.lsmul ℂ ℂ M).toLinearMap)).comp
      (TensorProduct.tensorTensorTensorComm ℂ R A R M).toLinearMap

/-- An `H`-equivariant algebraic vector bundle on `X = Spec A`: a finitely generated projective
`A`-module equipped with a compatible `R`-comodule coaction. -/
structure EquivVectorBundle {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [moduleC : Module ℂ Carrier]
  [moduleA : Module A Carrier]
  [scalarTower : IsScalarTower ℂ A Carrier]
  [finite : Module.Finite A Carrier]
  [projective : Module.Projective A Carrier]
  coact : Carrier →ₗ[ℂ] R ⊗[ℂ] Carrier
  counit_coact :
    ∀ v : Carrier,
      TensorProduct.lid ℂ Carrier
        (TensorProduct.map H.counit.toLinearMap LinearMap.id (coact v)) = v
  coassoc_coact :
    ∀ v : Carrier,
      TensorProduct.map LinearMap.id coact (coact v) =
        TensorProduct.assoc ℂ R R Carrier
          (TensorProduct.map H.comul.toLinearMap LinearMap.id (coact v))
  smul_coact :
    ∀ (a : A) (v : Carrier),
      coact (a • v) = tensorScalarAction R A Carrier (act.coact a ⊗ₜ[ℂ] coact v)

instance instAddCommGroupCarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : AddCommGroup E.Carrier := E.addCommGroup

instance instModuleCCarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : Module ℂ E.Carrier := E.moduleC

instance instModuleACarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : Module A E.Carrier := E.moduleA

instance instScalarTowerCarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : IsScalarTower ℂ A E.Carrier := E.scalarTower

instance instFiniteCarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : Module.Finite A E.Carrier := E.finite

instance instProjectiveCarrier {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : Module.Projective A E.Carrier := E.projective

/-- An `H`-equivariant `A`-linear morphism of `H`-equivariant vector bundles on `Spec A`. -/
structure EquivHom {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E F : EquivVectorBundle H act) where
  toLinearMap : E.Carrier →ₗ[A] F.Carrier
  equivariant :
    ∀ v : E.Carrier,
      F.coact (toLinearMap v) =
        TensorProduct.map LinearMap.id (toLinearMap.restrictScalars ℂ) (E.coact v)

/-- `0 → E' → E → E'' → 0` is an `H`-equivariant short exact sequence of vector bundles. -/
def IsEquivShortExact {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E' E E'' : EquivVectorBundle H act) : Prop :=
  ∃ (f : EquivHom E' E) (g : EquivHom E E''),
    Function.Injective f.toLinearMap ∧
      Function.Surjective g.toLinearMap ∧
      Function.Exact f.toLinearMap g.toLinearMap

/-- Canonical `ℂ`-linear map `M ⊗[ℂ] N →ₗ[ℂ] M ⊗[A] N` projecting from `⊗[ℂ]` to `⊗[A]`. -/
noncomputable def tensorToBase (A M N : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N] :
    (M ⊗[ℂ] N) →ₗ[ℂ] M ⊗[A] N :=
  TensorProduct.lift
    { toFun := fun m => (TensorProduct.mk A M N m).restrictScalars ℂ
      map_add' := fun m₁ m₂ => LinearMap.ext fun n => TensorProduct.add_tmul m₁ m₂ n
      map_smul' := fun c m => LinearMap.ext fun n => TensorProduct.smul_tmul' c m n }

/-- Diagonal coaction combination `(R ⊗[ℂ] E) ⊗[ℂ] (R ⊗[ℂ] F) →ₗ[ℂ] R ⊗[ℂ] T` sending
`(r ⊗ v) ⊗ (s ⊗ w)` to `(r * s) ⊗ e (v ⊗_A w)`. -/
noncomputable def tensorCoactCombine {R A : Type} [CommRing R] [Algebra ℂ R]
    [CommRing A] [Algebra ℂ A] {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    {E F T : EquivVectorBundle H act} (e : (E.Carrier ⊗[A] F.Carrier) ≃ₗ[A] T.Carrier) :
    ((R ⊗[ℂ] E.Carrier) ⊗[ℂ] (R ⊗[ℂ] F.Carrier)) →ₗ[ℂ] R ⊗[ℂ] T.Carrier :=
  (TensorProduct.map (LinearMap.mul' ℂ R)
    ((e.restrictScalars ℂ).toLinearMap.comp (tensorToBase A E.Carrier F.Carrier))).comp
      (TensorProduct.tensorTensorTensorComm ℂ R E.Carrier R F.Carrier).toLinearMap

/-- `T` represents the `H`-equivariant tensor product `E ⊗_A F` of two vector bundles `E, F`. -/
def IsEquivTensor {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E F T : EquivVectorBundle H act) : Prop :=
  ∃ e : (E.Carrier ⊗[A] F.Carrier) ≃ₗ[A] T.Carrier,
    ∀ (v : E.Carrier) (w : F.Carrier),
      T.coact (e (v ⊗ₜ[A] w)) = tensorCoactCombine e (E.coact v ⊗ₜ[ℂ] F.coact w)

/-- The trivial rank-one `H`-equivariant vector bundle `𝒪_X` on `X = Spec A`. -/
noncomputable def unitBundle {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) : EquivVectorBundle H act where
  Carrier := A
  coact := act.coact.toLinearMap
  counit_coact := act.counit_coact
  coassoc_coact := act.coassoc_coact
  smul_coact a b :=
    (map_mul act.coact a b).trans
      (LinearMap.congr_fun
        (show LinearMap.mul' ℂ (R ⊗[ℂ] A) = tensorScalarAction R A A from
          TensorProduct.ext (TensorProduct.ext (LinearMap.ext fun r => LinearMap.ext fun a' =>
            TensorProduct.ext (LinearMap.ext fun s => LinearMap.ext fun b' =>
              Algebra.TensorProduct.tmul_mul_tmul r s a' b'))))
        (act.coact a ⊗ₜ[ℂ] act.coact b))

/-- Defining ideal of the equivariant Grothendieck ring `K_0^H(X)`: short exact sequence
additivity `[E] = [E'] + [E'']`, tensor-product multiplication `[E] * [F] = [E ⊗_A F]`, and
unit `1 = [𝒪_X]`. -/
noncomputable def k0RelIdeal {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) :
    Ideal (MvPolynomial (EquivVectorBundle H act) ℤ) :=
  Ideal.span
    ({ p | ∃ E' E E'' : EquivVectorBundle H act,
        IsEquivShortExact E' E E'' ∧
          p = MvPolynomial.X E - MvPolynomial.X E' - MvPolynomial.X E'' } ∪
     { p | ∃ E F T : EquivVectorBundle H act,
        IsEquivTensor E F T ∧
          p = MvPolynomial.X E * MvPolynomial.X F - MvPolynomial.X T } ∪
     { 1 - MvPolynomial.X (unitBundle H act) })

/-- The equivariant Grothendieck ring `K_0^H(X)` of `H`-equivariant vector bundles on `Spec A`. -/
abbrev K0 {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) : Type 1 :=
  MvPolynomial (EquivVectorBundle H act) ℤ ⧸ k0RelIdeal H act

/-- Class `[E] ∈ K_0^H(X)` of an `H`-equivariant vector bundle `E`. -/
noncomputable def k0Class {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {H : AlgebraicGroupStruct R} {act : GroupCoaction H A}
    (E : EquivVectorBundle H act) : K0 H act :=
  Ideal.Quotient.mk (k0RelIdeal H act) (MvPolynomial.X E)

/-- The complexified equivariant Grothendieck ring `K^H(X) = ℂ ⊗[ℤ] K_0^H(X)`. -/
abbrev KH {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A) : Type 1 :=
  ℂ ⊗[ℤ] K0 H act

/-- `P` represents the pullback `π* V = A ⊗[ℂ] V` of an `H`-equivariant vector bundle `V` on
`pt = Spec ℂ` along the projection `π : X = Spec A → Spec ℂ`. -/
def IsPullbackBundle {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    {H : AlgebraicGroupStruct R} (act : GroupCoaction H A)
    (V : EquivVectorBundle H (pointCoaction H)) (P : EquivVectorBundle H act) : Prop :=
  ∃ e : (A ⊗[ℂ] V.Carrier) ≃ₗ[A] P.Carrier,
    ∀ (a : A) (v : V.Carrier),
      P.coact (e (a ⊗ₜ[ℂ] v)) =
        tensorScalarAction R A P.Carrier
          (act.coact a ⊗ₜ[ℂ]
            TensorProduct.map LinearMap.id
              ((e.restrictScalars ℂ).toLinearMap.comp (TensorProduct.mk ℂ A V.Carrier 1))
              (V.coact v))

/-- `piStar : K^H(pt) →ₐ[ℂ] K^H(X)` is the pullback homomorphism induced by `π : X → pt`:
for every `H`-equivariant vector bundle `V` on `pt` and pullback `P ≅ A ⊗[ℂ] V` on `X`,
`piStar (1 ⊗ [V]) = 1 ⊗ [P]`. (Since the classes `1 ⊗ [V]` generate `K^H(pt)` as a `ℂ`-algebra,
this uniquely specifies `π*`.) -/
def IsPullbackHom {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (H : AlgebraicGroupStruct R) (act : GroupCoaction H A)
    (piStar : KH H (pointCoaction H) →ₐ[ℂ] KH H act) : Prop :=
  ∀ (V : EquivVectorBundle H (pointCoaction H)) (P : EquivVectorBundle H act),
    IsPullbackBundle act V P →
      piStar (1 ⊗ₜ[ℤ] k0Class V) = 1 ⊗ₜ[ℤ] k0Class P

/-- MathOverflow 485497: for every affine algebraic variety `X = Spec A` over `ℂ` with an action
of an affine algebraic group `H = Spec R` and a commuting `ℂˣ`-action contracting `X` to a point,
the pullback homomorphism `π* : K^H(pt) → K^H(X)` is an isomorphism of complexified Grothendieck
rings. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsReduced R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
      (H : AlgebraicGroupStruct R)
      (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
      (act : GroupCoaction H A),
      Nonempty (ContractingGmAction H act) →
        ∀ piStar : KH H (pointCoaction H) →ₐ[ℂ] KH H act,
          IsPullbackHom H act piStar → Function.Bijective piStar := by
  sorry

end OMA.S_mo_485497
