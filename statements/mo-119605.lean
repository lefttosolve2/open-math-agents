import Mathlib

/-!
# Stratification by gerbes of a symmetric power of a gerbe

Source: https://mathoverflow.net/questions/119605

Over `ℂ`, given a curve `C` (modeled as a functor of points on commutative `ℂ`-algebras with
`Σ₂`-torsor descent, instantiated explicitly on the smooth projective curve `ℙ¹_ℂ`), the neutral
gerbe `C / G_m` has second symmetric power `X = (C / G_m × C / G_m) / Σ₂`.
An `R`-point of `X` consists of a finite étale `Σ₂`-torsor `S / R`, an `S`-point `x ∈ C(S)`, and
a Zariski-locally free rank-1 `S`-module `L`.

This file states the explicit two-stratum stratification by gerbes `X = U ⊔ Z`:
1. The open off-diagonal stratum `U` (where `x` and `τ^* x` are everywhere distinct) is a neutral
   étale gerbe over `C^{(2)} \ Δ` whose inertia group at `(S, x, L)` is the Weil-restriction
   2-torus `(Res_{S/R} G_m)(R) = Sˣ` (étale-locally `G_m²`, but non-constant on `C = ℙ¹_ℂ`).
2. The closed diagonal stratum `Z` (where `τ^* x = x`) is a neutral étale gerbe over `Δ ≅ C`
   decoupling as `C × B(G_m ≀ Σ₂)`, whose inertia group at the trivial section is the wreath
   product `(G_m² ⋊ Σ₂)(R)` (non-abelian over every field `K / ℂ`, isomorphic to
   `(Kˣ × Kˣ) ⋊ Equiv.Perm (Fin 2)`).
3. Every field-valued point of `X` lies in `U` or `Z`, and `U` and `Z` are disjoint on every
   nontrivial `ℂ`-algebra; on `C = ℙ¹_ℂ`, the open inertia is genuinely twisted (`Sˣ ≇ Rˣ × Rˣ`)
   and abelian over `ℂ`, while the diagonal inertia is non-abelian over `ℂ`.
-/

namespace OMA.S_mo_119605

open scoped TensorProduct

noncomputable section

/-- A commutative `ℂ`-algebra in `Type`. -/
structure CAlg where
  carrier : Type
  commRing : CommRing carrier
  algebra : Algebra ℂ carrier

instance instCommRingCAlg (R : CAlg) : CommRing R.carrier := R.commRing
instance instAlgebraCAlg (R : CAlg) : Algebra ℂ R.carrier := R.algebra

/-- Construct a `CAlg` from a commutative `ℂ`-algebra. -/
def CAlg.of (R : Type) [CommRing R] [Algebra ℂ R] : CAlg :=
  ⟨R, inferInstance, inferInstance⟩

/-- The base field `ℂ` as a `CAlg`. -/
def CAlg.complex : CAlg :=
  CAlg.of ℂ

/-- Product `R × S` as a `ℂ`-algebra. -/
def CAlg.prod (R S : CAlg) : CAlg where
  carrier := R.carrier × S.carrier
  commRing := inferInstance
  algebra := inferInstance

/-- Product `R × R` as a `ℂ`-algebra. -/
def CAlg.prodSelf (R : CAlg) : CAlg :=
  CAlg.prod R R

/-- A finite étale covering family of `Spec R` (Stacks Project Tag 0217): finitely many étale
`ℂ`-algebra morphisms `R → A_i` that are jointly surjective on `PrimeSpectrum R`. -/
structure EtaleCover (R : CAlg) where
  idx : Type
  fintype_idx : Fintype idx
  chart : idx → CAlg
  map : ∀ i, R.carrier →ₐ[ℂ] (chart i).carrier
  etale : ∀ i, @Algebra.Etale R.carrier (chart i).carrier _ _ (map i).toRingHom.toAlgebra
  surj : ∀ 𝔭 : PrimeSpectrum R.carrier,
    ∃ (i : idx) (𝔮 : PrimeSpectrum (chart i).carrier),
      PrimeSpectrum.comap (map i).toRingHom 𝔮 = 𝔭

/-- The canonical Galois map `S ⊗[R] S → S × S`, `a ⊗ b ↦ (a * b, a * τ b)`. -/
def galoisMap {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (τ : S ≃ₐ[R] S) :
    S ⊗[R] S → S × S :=
  Algebra.TensorProduct.lift
    (AlgHom.prod (AlgHom.id R S) (AlgHom.id R S))
    (AlgHom.prod (AlgHom.id R S) τ.toAlgHom)
    (fun _ _ => Commute.all _ _)

/-- A finite étale `Σ₂`-torsor over `R` (quadratic étale `Σ₂`-Galois `R`-algebra). -/
structure Sigma2Torsor (R : CAlg) where
  alg : CAlg
  structMap : R.carrier →ₐ[ℂ] alg.carrier
  inv : @AlgEquiv R.carrier alg.carrier alg.carrier _ _ _
    structMap.toRingHom.toAlgebra structMap.toRingHom.toAlgebra
  inv_inv : ∀ s : alg.carrier, inv (inv s) = s
  etale : @Algebra.Etale R.carrier alg.carrier _ _ structMap.toRingHom.toAlgebra
  faithfullyFlat : @Module.FaithfullyFlat R.carrier alg.carrier _ _
    structMap.toRingHom.toAlgebra.toModule
  galoisIso :
    letI : Algebra R.carrier alg.carrier := structMap.toRingHom.toAlgebra
    Function.Bijective (galoisMap inv)

/-- The `ℂ`-algebra automorphism underlying `S.inv`. -/
def Sigma2Torsor.invC {R : CAlg} (S : Sigma2Torsor R) : S.alg.carrier →ₐ[ℂ] S.alg.carrier where
  toFun := S.inv
  map_one' := S.inv.map_one
  map_mul' := S.inv.map_mul
  map_zero' := S.inv.map_zero
  map_add' := S.inv.map_add
  commutes' c :=
    letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
    let h1 : algebraMap ℂ S.alg.carrier c = S.structMap (algebraMap ℂ R.carrier c) :=
      (S.structMap.commutes c).symm
    let h2 : S.inv (S.structMap (algebraMap ℂ R.carrier c)) =
        S.structMap (algebraMap ℂ R.carrier c) :=
      S.inv.commutes (algebraMap ℂ R.carrier c)
    (congrArg S.inv h1).trans (h2.trans h1.symm)

/-- A `Σ₂`-equivariant `R`-algebra isomorphism between two `Σ₂`-torsors over `R`. -/
structure Sigma2TorsorIso {R : CAlg} (S₁ S₂ : Sigma2Torsor R) where
  toEquiv : @AlgEquiv R.carrier S₁.alg.carrier S₂.alg.carrier _ _ _
    S₁.structMap.toRingHom.toAlgebra S₂.structMap.toRingHom.toAlgebra
  comm_inv : ∀ s, toEquiv (S₁.inv s) = S₂.inv (toEquiv s)

/-- The ring isomorphism underlying a `Sigma2TorsorIso`. -/
def Sigma2TorsorIso.toRingEquiv {R : CAlg} {S₁ S₂ : Sigma2Torsor R}
    (σ : Sigma2TorsorIso S₁ S₂) : S₁.alg.carrier ≃+* S₂.alg.carrier :=
  letI : Algebra R.carrier S₁.alg.carrier := S₁.structMap.toRingHom.toAlgebra
  letI : Algebra R.carrier S₂.alg.carrier := S₂.structMap.toRingHom.toAlgebra
  σ.toEquiv.toRingEquiv

/-- The `ℂ`-algebra morphism underlying a `Sigma2TorsorIso`. -/
def Sigma2TorsorIso.toAlgHomC {R : CAlg} {S₁ S₂ : Sigma2Torsor R}
    (σ : Sigma2TorsorIso S₁ S₂) : S₁.alg.carrier →ₐ[ℂ] S₂.alg.carrier where
  toFun := σ.toEquiv
  map_one' := σ.toEquiv.map_one
  map_mul' := σ.toEquiv.map_mul
  map_zero' := σ.toEquiv.map_zero
  map_add' := σ.toEquiv.map_add
  commutes' c :=
    letI : Algebra R.carrier S₁.alg.carrier := S₁.structMap.toRingHom.toAlgebra
    letI : Algebra R.carrier S₂.alg.carrier := S₂.structMap.toRingHom.toAlgebra
    let h1 : algebraMap ℂ S₁.alg.carrier c = S₁.structMap (algebraMap ℂ R.carrier c) :=
      (S₁.structMap.commutes c).symm
    let h2 : σ.toEquiv (S₁.structMap (algebraMap ℂ R.carrier c)) =
        S₂.structMap (algebraMap ℂ R.carrier c) :=
      σ.toEquiv.commutes (algebraMap ℂ R.carrier c)
    (congrArg σ.toEquiv h1).trans (h2.trans (S₂.structMap.commutes c))

/-- A Zariski-locally free rank-1 module (line bundle / `G_m`-torsor) over `Spec S`. -/
structure LineBundle (S : CAlg) where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module S.carrier carrier
  locallyFreeRankOne :
    ∃ (n : ℕ) (f : Fin n → S.carrier),
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ i : Fin n,
        Nonempty
          (@LinearEquiv (Localization.Away (f i)) (Localization.Away (f i)) _ _
            (RingHom.id (Localization.Away (f i))) (RingHom.id (Localization.Away (f i))) _ _
            (LocalizedModule (Submonoid.powers (f i)) carrier) (Localization.Away (f i))
            _ _ _ _)

instance instAddCommGroupLineBundle {S : CAlg} (L : LineBundle S) : AddCommGroup L.carrier :=
  L.addCommGroup
instance instModuleLineBundle {S : CAlg} (L : LineBundle S) : Module S.carrier L.carrier :=
  L.module

/-- A functor of points `C` on `CAlg` satisfying `Σ₂`-torsor descent, Zariski product separation,
and field-extension injectivity (satisfied by every separated `ℂ`-scheme, in particular every
smooth projective curve over `ℂ`). -/
structure CSheaf where
  obj : CAlg → Type
  map : ∀ {R S : CAlg}, (R.carrier →ₐ[ℂ] S.carrier) → obj R → obj S
  map_id : ∀ {R : CAlg} (x : obj R), map (AlgHom.id ℂ R.carrier) x = x
  map_comp : ∀ {R S T : CAlg} (g : S.carrier →ₐ[ℂ] T.carrier) (f : R.carrier →ₐ[ℂ] S.carrier)
    (x : obj R), map (g.comp f) x = map g (map f x)
  sigma2Descent : ∀ {R : CAlg} (S : Sigma2Torsor R),
    Function.Bijective
      (fun x : obj R =>
        (⟨map S.structMap x,
          letI : Algebra R.carrier S.alg.carrier := S.structMap.toRingHom.toAlgebra
          (map_comp S.invC S.structMap x).symm.trans
            (congrArg (fun h => map h x)
              (AlgHom.ext fun r => S.inv.commutes r))⟩ :
          { y : obj S.alg // map S.invC y = y }))
  field_inj : ∀ {K L : Type} [Field K] [Algebra ℂ K] [Field L] [Algebra ℂ L]
    (f : K →ₐ[ℂ] L), Function.Injective (map (R := CAlg.of K) (S := CAlg.of L) f)
  prod_inj : ∀ (R₁ R₂ : CAlg),
    Function.Injective
      (fun x : obj (CAlg.prod R₁ R₂) =>
        (map (AlgHom.fst ℂ R₁.carrier R₂.carrier) x,
          map (AlgHom.snd ℂ R₁.carrier R₂.carrier) x))

/-- Unimodularity of a vector `(a, b) ∈ R × R`: `a` and `b` generate the unit ideal. -/
def IsUnimodularVec (R : CAlg) (v : R.carrier × R.carrier) : Prop :=
  ∃ a b : R.carrier, a * v.1 + b * v.2 = 1

/-- Base change of an `R`-submodule `M ⊆ R × R` along `f : R →ₐ[ℂ] S`. -/
def spanMap {R S : CAlg} (f : R.carrier →ₐ[ℂ] S.carrier)
    (M : Submodule R.carrier (R.carrier × R.carrier)) :
    Submodule S.carrier (S.carrier × S.carrier) :=
  Submodule.span S.carrier (Prod.map f f '' (M : Set (R.carrier × R.carrier)))

/-- `R`-points of the smooth projective curve `ℙ¹_ℂ`: submodules `M ⊆ R × R` that are
étale-locally generated by a unimodular vector. -/
def P1Obj (R : CAlg) : Type :=
  { M : Submodule R.carrier (R.carrier × R.carrier) //
    ∃ cov : EtaleCover R, ∀ i : cov.idx,
      ∃ v : (cov.chart i).carrier × (cov.chart i).carrier,
        IsUnimodularVec (cov.chart i) v ∧
        spanMap (cov.map i) M = Submodule.span (cov.chart i).carrier {v} }

/-- An `R`-point of the second symmetric power stack `X = (C / G_m × C / G_m) / Σ₂`. -/
structure Sym2GerbeObj (C : CSheaf) (R : CAlg) where
  torsor : Sigma2Torsor R
  pt : C.obj torsor.alg
  bundle : LineBundle torsor.alg

/-- A `σ`-semilinear module isomorphism along a ring isomorphism `σ : R ≃+* S`. -/
structure SemilinearIso {R S : Type} [Semiring R] [Semiring S] (σ : R ≃+* S)
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] extends M ≃+ N where
  map_smul' : ∀ (r : R) (m : M), toFun (r • m) = σ r • toFun m

/-- An isomorphism in the groupoid `X(R) = ((C / G_m × C / G_m) / Σ₂)(R)`. -/
structure Sym2GerbeIso {C : CSheaf} {R : CAlg} (ξ₁ ξ₂ : Sym2GerbeObj C R) where
  torsorIso : Sigma2TorsorIso ξ₁.torsor ξ₂.torsor
  map_pt : C.map torsorIso.toAlgHomC ξ₁.pt = ξ₂.pt
  bundleIso :
    SemilinearIso torsorIso.toRingEquiv ξ₁.bundle.carrier ξ₂.bundle.carrier

/-- The automorphism (inertia) group of an object `ξ ∈ X(R)`. -/
def Sym2GerbeAut {C : CSheaf} {R : CAlg} (ξ : Sym2GerbeObj C R) : Type :=
  Sym2GerbeIso ξ ξ

instance instMulSym2GerbeAut {C : CSheaf} {R : CAlg} (ξ : Sym2GerbeObj C R) :
    Mul (Sym2GerbeAut ξ) where
  mul a b :=
    letI : Algebra R.carrier ξ.torsor.alg.carrier := ξ.torsor.structMap.toRingHom.toAlgebra
    { torsorIso :=
        { toEquiv := b.torsorIso.toEquiv.trans a.torsorIso.toEquiv
          comm_inv := fun s =>
            (congrArg a.torsorIso.toEquiv (b.torsorIso.comm_inv s)).trans
              (a.torsorIso.comm_inv (b.torsorIso.toEquiv s)) }
      map_pt :=
        (C.map_comp a.torsorIso.toAlgHomC b.torsorIso.toAlgHomC ξ.pt).trans
          ((congrArg (C.map a.torsorIso.toAlgHomC) b.map_pt).trans a.map_pt)
      bundleIso :=
        { toAddEquiv := b.bundleIso.toAddEquiv.trans a.bundleIso.toAddEquiv
          map_smul' := fun s m =>
            (congrArg a.bundleIso.toFun (b.bundleIso.map_smul' s m)).trans
              (a.bundleIso.map_smul' (b.torsorIso.toEquiv s) (b.bundleIso.toFun m)) } }

/-- Off-diagonal condition (open stratum `U`): at every field-valued point of `Spec S`,
`x` and `τ^* x` are distinct. -/
def IsOffDiag (C : CSheaf) {R : CAlg} (S : Sigma2Torsor R) (x : C.obj S.alg) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℂ K] (φ : S.alg.carrier →ₐ[ℂ] K),
    C.map (S := CAlg.of K) φ x ≠ C.map (S := CAlg.of K) (φ.comp S.invC) x

/-- Diagonal condition (closed stratum `Z`): `τ^* x = x`. -/
def IsOnDiag (C : CSheaf) {R : CAlg} (S : Sigma2Torsor R) (x : C.obj S.alg) : Prop :=
  C.map S.invC x = x

/-- Base change of an `S`-point and `Σ₂`-torsor along `f : R →ₐ[ℂ] R'`: two objects `ξ₁, ξ₂`
over `R` become isomorphic after pulling back along `f`. -/
def PullbackIso {C : CSheaf} {R R' : CAlg} (f : R.carrier →ₐ[ℂ] R'.carrier)
    (ξ₁ ξ₂ : Sym2GerbeObj C R) : Prop :=
  letI : Algebra R.carrier R'.carrier := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R.carrier R'.carrier :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  letI : Algebra R.carrier ξ₁.torsor.alg.carrier := ξ₁.torsor.structMap.toRingHom.toAlgebra
  letI : Algebra R.carrier ξ₂.torsor.alg.carrier := ξ₂.torsor.structMap.toRingHom.toAlgebra
  let S₁' : CAlg :=
    { carrier := R'.carrier ⊗[R.carrier] ξ₁.torsor.alg.carrier
      commRing := inferInstance
      algebra := Algebra.TensorProduct.leftAlgebra }
  let S₂' : CAlg :=
    { carrier := R'.carrier ⊗[R.carrier] ξ₂.torsor.alg.carrier
      commRing := inferInstance
      algebra := Algebra.TensorProduct.leftAlgebra }
  let inc₁ : ξ₁.torsor.alg.carrier →ₐ[ℂ] S₁'.carrier :=
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun c =>
        let h1 : algebraMap ℂ ξ₁.torsor.alg.carrier c =
            ξ₁.torsor.structMap (algebraMap ℂ R.carrier c) :=
          (ξ₁.torsor.structMap.commutes c).symm
        let h2 : Algebra.TensorProduct.includeRight
            (ξ₁.torsor.structMap (algebraMap ℂ R.carrier c)) =
            (algebraMap R.carrier R'.carrier (algebraMap ℂ R.carrier c)) ⊗ₜ[R.carrier] (1 : _) :=
          (Algebra.TensorProduct.tmul_one_eq_one_tmul
            (algebraMap ℂ R.carrier c)).symm
        (congrArg Algebra.TensorProduct.includeRight h1).trans
          (h2.trans (congrArg (· ⊗ₜ[R.carrier] (1 : _)) (f.commutes c))) }
  let inc₂ : ξ₂.torsor.alg.carrier →ₐ[ℂ] S₂'.carrier :=
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun c =>
        let h1 : algebraMap ℂ ξ₂.torsor.alg.carrier c =
            ξ₂.torsor.structMap (algebraMap ℂ R.carrier c) :=
          (ξ₂.torsor.structMap.commutes c).symm
        let h2 : Algebra.TensorProduct.includeRight
            (ξ₂.torsor.structMap (algebraMap ℂ R.carrier c)) =
            (algebraMap R.carrier R'.carrier (algebraMap ℂ R.carrier c)) ⊗ₜ[R.carrier] (1 : _) :=
          (Algebra.TensorProduct.tmul_one_eq_one_tmul
            (algebraMap ℂ R.carrier c)).symm
        (congrArg Algebra.TensorProduct.includeRight h1).trans
          (h2.trans (congrArg (· ⊗ₜ[R.carrier] (1 : _)) (f.commutes c))) }
  letI : Algebra ξ₁.torsor.alg.carrier S₁'.carrier := inc₁.toRingHom.toAlgebra
  letI : Algebra ξ₂.torsor.alg.carrier S₂'.carrier := inc₂.toRingHom.toAlgebra
  let τ₁' := Algebra.TensorProduct.congr (AlgEquiv.refl : R'.carrier ≃ₐ[R.carrier] R'.carrier)
    ξ₁.torsor.inv
  let τ₂' := Algebra.TensorProduct.congr (AlgEquiv.refl : R'.carrier ≃ₐ[R.carrier] R'.carrier)
    ξ₂.torsor.inv
  ∃ σ : S₁'.carrier ≃ₐ[R'.carrier] S₂'.carrier,
    (∀ z, σ (τ₁' z) = τ₂' (σ z)) ∧
    C.map
      { toRingHom := σ.toRingHom
        commutes' := fun c => σ.commutes (algebraMap ℂ R'.carrier c) }
      (C.map inc₁ ξ₁.pt) = C.map inc₂ ξ₂.pt ∧
    Nonempty
      (SemilinearIso σ.toRingEquiv
        (S₁'.carrier ⊗[ξ₁.torsor.alg.carrier] ξ₁.bundle.carrier)
        (S₂'.carrier ⊗[ξ₂.torsor.alg.carrier] ξ₂.bundle.carrier))

/-- Two objects of `X(R)` are étale-locally isomorphic if they become isomorphic over every
chart of some `EtaleCover R`. -/
def EtaleLocallyIso {C : CSheaf} {R : CAlg} (ξ₁ ξ₂ : Sym2GerbeObj C R) : Prop :=
  ∃ cov : EtaleCover R, ∀ i : cov.idx, PullbackIso (cov.map i) ξ₁ ξ₂

/-- Coarse-space equivalence on `Σ₂`-torsor pairs `(S, x)` over `R`. -/
def SameSym2Base {C : CSheaf} {R : CAlg} (ξ₁ ξ₂ : Sym2GerbeObj C R) : Prop :=
  ∃ σ : Sigma2TorsorIso ξ₁.torsor ξ₂.torsor, C.map σ.toAlgHomC ξ₁.pt = ξ₂.pt

/-- An object of the classifying stack `B(G_m ≀ Σ₂)` over `R`: a `Σ₂`-torsor `S / R` together
with a line bundle `L` over `S`. -/
structure BGmWreathS2Obj (R : CAlg) where
  torsor : Sigma2Torsor R
  bundle : LineBundle torsor.alg

/-- An isomorphism in `B(G_m ≀ Σ₂)(R)`. -/
structure BGmWreathS2Iso {R : CAlg} (b₁ b₂ : BGmWreathS2Obj R) where
  torsorIso : Sigma2TorsorIso b₁.torsor b₂.torsor
  bundleIso :
    SemilinearIso torsorIso.toRingEquiv b₁.bundle.carrier b₂.bundle.carrier

/-- The algebraic wreath-product group `(G_m ≀ Σ₂)(R) = (G_m² ⋊ Σ₂)(R)` evaluated on `R`:
pairs `(σ, u)` where `σ : (R × R) ≃ₐ[R] (R × R)` commutes with swap and `u : (R × R)ˣ`. -/
structure WreathGmS2 (R : CAlg) where
  perm : { σ : (R.carrier × R.carrier) ≃ₐ[R.carrier] (R.carrier × R.carrier) //
    ∀ p : R.carrier × R.carrier, σ (p.2, p.1) = ((σ p).2, (σ p).1) }
  unit : (R.carrier × R.carrier)ˣ

instance instMulWreathGmS2 (R : CAlg) : Mul (WreathGmS2 R) where
  mul a b :=
    { perm :=
        ⟨b.perm.1.trans a.perm.1, fun p =>
          (congrArg a.perm.1 (b.perm.2 p)).trans (a.perm.2 (b.perm.1 p))⟩
      unit := a.unit * Units.map a.perm.1.toRingHom.toMonoidHom b.unit }

/-- Explicit field-level wreath product `(Kˣ × Kˣ) ⋊ Equiv.Perm (Fin 2)`. -/
structure WreathGmS2Field (K : CAlg) where
  perm : Equiv.Perm (Fin 2)
  unit : K.carrierˣ × K.carrierˣ

instance instMulWreathGmS2Field (K : CAlg) : Mul (WreathGmS2Field K) where
  mul a b :=
    { perm := a.perm * b.perm
      unit :=
        if a.perm 0 = 0 then (a.unit.1 * b.unit.1, a.unit.2 * b.unit.2)
        else (a.unit.1 * b.unit.2, a.unit.2 * b.unit.1) }

end

/-- MathOverflow 119605: Explicit two-stratum stratification by gerbes of
`X = (C / G_m × C / G_m) / Σ₂` over `ℂ` into its open off-diagonal gerbe `U → C^{(2)} \ Δ`
(banded by the Weil-restriction 2-torus `Res_{S/R}(G_m)`) and its closed diagonal gerbe
`Z ≃ C × B(G_m ≀ Σ₂) → C` (banded by the constant non-abelian wreath product `G_m² ⋊ Σ₂`),
together with explicit non-constancy of the open band and inertia jump on `C = ℙ¹_ℂ`. -/
theorem main :
    -- (1) Disjointness on nontrivial rings and exhaustion on all field points `|X| = |U| ⊔ |Z|`
    (∀ (C : CSheaf) (R : CAlg) [Nontrivial R.carrier] (ξ : Sym2GerbeObj C R),
      ¬ (IsOffDiag C ξ.torsor ξ.pt ∧ IsOnDiag C ξ.torsor ξ.pt)) ∧
    (∀ (C : CSheaf) (K : Type) [Field K] [Algebra ℂ K] (ξ : Sym2GerbeObj C (CAlg.of K)),
      IsOffDiag C ξ.torsor ξ.pt ∨ IsOnDiag C ξ.torsor ξ.pt) ∧
    -- (2) Open stratum U → C^(2) \ Δ is a neutral étale gerbe banded by Res_{S/R}(G_m)
    (∀ (C : CSheaf) (R : CAlg) (S : Sigma2Torsor R) (x : C.obj S.alg),
      IsOffDiag C S x →
        (∃ ξ : Sym2GerbeObj C R,
          IsOffDiag C ξ.torsor ξ.pt ∧
          ∃ σ : Sigma2TorsorIso ξ.torsor S, C.map σ.toAlgHomC ξ.pt = x) ∧
        (∀ ξ₁ ξ₂ : Sym2GerbeObj C R,
          IsOffDiag C ξ₁.torsor ξ₁.pt → IsOffDiag C ξ₂.torsor ξ₂.pt →
          SameSym2Base ξ₁ ξ₂ → EtaleLocallyIso ξ₁ ξ₂) ∧
        (∀ ξ : Sym2GerbeObj C R,
          IsOffDiag C ξ.torsor ξ.pt →
          Nonempty (Sym2GerbeAut ξ ≃* ξ.torsor.alg.carrierˣ))) ∧
    -- (3) Closed diagonal stratum Z → C is a neutral étale gerbe equivalent to C × B(G_m ≀ Σ₂)
    (∀ (C : CSheaf) (R : CAlg),
      (∃ s : C.obj R → Sym2GerbeObj C R,
        (∀ x₀, IsOnDiag C (s x₀).torsor (s x₀).pt) ∧
        (∀ x₀, C.map (s x₀).torsor.structMap x₀ = (s x₀).pt) ∧
        (∀ x₀, Nonempty (Sym2GerbeAut (s x₀) ≃* WreathGmS2 R))) ∧
      (∀ ξ₁ ξ₂ : Sym2GerbeObj C R,
        IsOnDiag C ξ₁.torsor ξ₁.pt → IsOnDiag C ξ₂.torsor ξ₂.pt →
        (∃ x₀ : C.obj R,
          C.map ξ₁.torsor.structMap x₀ = ξ₁.pt ∧
          C.map ξ₂.torsor.structMap x₀ = ξ₂.pt) →
        EtaleLocallyIso ξ₁ ξ₂) ∧
      (∃ e : { ξ : Sym2GerbeObj C R // IsOnDiag C ξ.torsor ξ.pt } ≃
          C.obj R × BGmWreathS2Obj R,
        ∀ ξ,
          C.map ξ.1.torsor.structMap (e ξ).1 = ξ.1.pt ∧
          (e ξ).2 = ⟨ξ.1.torsor, ξ.1.bundle⟩) ∧
      (∀ (ξ₁ ξ₂ : { ξ : Sym2GerbeObj C R // IsOnDiag C ξ.torsor ξ.pt })
          (x₁ x₂ : C.obj R),
        C.map ξ₁.1.torsor.structMap x₁ = ξ₁.1.pt →
        C.map ξ₂.1.torsor.structMap x₂ = ξ₂.1.pt →
        Nonempty
          (Sym2GerbeIso ξ₁.1 ξ₂.1 ≃
            (PLift (x₁ = x₂) ×
              BGmWreathS2Iso ⟨ξ₁.1.torsor, ξ₁.1.bundle⟩ ⟨ξ₂.1.torsor, ξ₂.1.bundle⟩)))) ∧
    -- (4) Field-level wreath product is (Kˣ × Kˣ) ⋊ Σ₂ and non-abelian
    (∀ (K : Type) [Field K] [Algebra ℂ K],
      Nonempty (WreathGmS2 (CAlg.of K) ≃* WreathGmS2Field (CAlg.of K)) ∧
      ∃ a b : WreathGmS2 (CAlg.of K), a * b ≠ b * a) ∧
    -- (5) Smooth projective curve C = ℙ¹_ℂ realizes CSheaf with genuinely non-constant open
    -- band Res_{S/R}(G_m) ≇ G_m² and abelian-vs-nonabelian inertia jump across the diagonal
    (∃ P1 : CSheaf,
      (∀ R : CAlg, P1.obj R = P1Obj R) ∧
      (∃ (R : CAlg) (ξ : Sym2GerbeObj P1 R),
        IsOffDiag P1 ξ.torsor ξ.pt ∧
        IsEmpty (Sym2GerbeAut ξ ≃* (R.carrierˣ × R.carrierˣ))) ∧
      (∃ (ξU ξZ : Sym2GerbeObj P1 CAlg.complex),
        IsOffDiag P1 ξU.torsor ξU.pt ∧
        IsOnDiag P1 ξZ.torsor ξZ.pt ∧
        (∀ a b : Sym2GerbeAut ξU, a * b = b * a) ∧
        (∃ a b : Sym2GerbeAut ξZ, a * b ≠ b * a))) := by
  sorry

end OMA.S_mo_119605
