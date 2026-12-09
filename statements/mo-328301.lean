import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# MathOverflow 328301: Associated graded functor and products of filtered k-coalgebras

Source: https://mathoverflow.net/questions/328301
Asked by Victor TC, April 17, 2019.

Given two (not necessarily cocommutative) `k`-coalgebras `C₁` and `C₂` over a field `k` equipped
with admissible filtrations (`F₀ Cᵢ = 0`, `F` increasing and exhaustive with `colim_k F_k Cᵢ = Cᵢ`,
and compatible with comultiplication), consider their alternating-tensor-product coalgebra
`C₁ ⊓ C₂ = C₁ ⊕ C₂ ⊕ (C₁ ⊗ C₂) ⊕ (C₂ ⊗ C₁) ⊕ (C₁ ⊗ C₂ ⊗ C₁) ⊕ ⋯` (the categorical product of
conilpotent non-counital coassociative `k`-coalgebras, dual to the coproduct of non-unital
associative `k`-algebras) endowed with the filtration
`F_k(C₁ ⊓ C₂) = ∑_{p + q = k} (F_p C₁ ⊓ F_q C₂)`.

The question asks whether there is an isomorphism of graded `k`-coalgebras
`Gr(C₁ ⊓ C₂) ≅ Gr(C₁) ⊓ Gr(C₂)`.
-/

namespace OMA.S_mo_328301

open scoped DirectSum TensorProduct

/-- A non-counital coassociative `K`-coalgebra (not assumed cocommutative). -/
structure NonCounitalCoalg (K : Type*) [Field K] where
  /-- Underlying vector space of the coalgebra. -/
  Carrier : Type
  /-- Additive group structure on `Carrier`. -/
  [instAddCommGroup : AddCommGroup Carrier]
  /-- `K`-module structure on `Carrier`. -/
  [instModule : Module K Carrier]
  /-- Comultiplication `Δ : C →ₗ[K] C ⊗[K] C`. -/
  comul : Carrier →ₗ[K] Carrier ⊗[K] Carrier
  /-- Coassociativity `assoc ∘ (Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`. -/
  coassoc :
    (TensorProduct.assoc K Carrier Carrier Carrier).toLinearMap.comp
      ((comul.rTensor Carrier).comp comul) =
    (comul.lTensor Carrier).comp comul

instance instAddCommGroupCarrier {K : Type*} [Field K] (C : NonCounitalCoalg K) :
    AddCommGroup C.Carrier :=
  C.instAddCommGroup

instance instModuleCarrier {K : Type*} [Field K] (C : NonCounitalCoalg K) :
    Module K C.Carrier :=
  C.instModule

/-- A positively graded non-counital coassociative `K`-coalgebra `D = ⨁_{n : ℕ} D_n` with `D_0 = 0`
and `Δ(D_k) ⊆ ∑_{p + q = k} (D_p ⊗ D_q)`. -/
structure GradedCoalg (K : Type*) [Field K] extends NonCounitalCoalg K where
  /-- Homogeneous subspace of degree `n`. -/
  deg : ℕ → Submodule K Carrier
  /-- Internal direct-sum decomposition `Carrier = ⨁_{n : ℕ} deg n`. -/
  isInternal : DirectSum.IsInternal deg
  /-- Positive grading `deg 0 = ⊥` (corresponding to `F_0 = 0`). -/
  deg_zero : deg 0 = ⊥
  /-- Compatibility of comultiplication with the grading. -/
  comul_deg : ∀ k : ℕ, (deg k).map comul ≤
    ∑ pq ∈ Finset.antidiagonal k,
      LinearMap.range (TensorProduct.map (deg pq.1).subtype (deg pq.2).subtype)

/-- An isomorphism of graded non-counital `K`-coalgebras. -/
structure GradedCoalgIso {K : Type*} [Field K] (D₁ D₂ : GradedCoalg K) where
  /-- Underlying `K`-linear equivalence. -/
  toLinearEquiv : D₁.Carrier ≃ₗ[K] D₂.Carrier
  /-- Preservation of comultiplication. -/
  map_comul :
    (TensorProduct.map toLinearEquiv.toLinearMap toLinearEquiv.toLinearMap).comp D₁.comul =
    D₂.comul.comp toLinearEquiv.toLinearMap
  /-- Preservation of each homogeneous degree component. -/
  map_deg : ∀ n : ℕ, (D₁.deg n).map toLinearEquiv.toLinearMap = D₂.deg n

/-- An admissible coalgebra filtration on `(M, Δ)`: `F 0 = ⊥`, `F` is monotone and exhaustive
(`⨆ k, F k = ⊤`), and `Δ(F k) ⊆ ∑_{p + q = k} im(F p ⊗ F q → M ⊗ M)` for every `k`. -/
def IsAdmFiltration {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (comul : M →ₗ[K] M ⊗[K] M) (F : ℕ → Submodule K M) : Prop :=
  F 0 = ⊥ ∧
  Monotone F ∧
  (⨆ k : ℕ, F k) = ⊤ ∧
  ∀ k : ℕ, (F k).map comul ≤
    ∑ pq ∈ Finset.antidiagonal k,
      LinearMap.range (TensorProduct.map (F pq.1).subtype (F pq.2).subtype)

/-- Submodule of `F n` formed by the preceding filtration step (`⊥` at `n = 0`, `F (n - 1)` for
`n ≥ 1`). -/
def prevStepSubmodule {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (n : ℕ) : Submodule K ↥(F n) :=
  if n = 0 then ⊥ else (F (n - 1)).comap (F n).subtype

/-- The `n`-th associated graded piece `Gr_n(F) = F_n / F_{n - 1}` (with `Gr_0(F) = F_0 / 0`). -/
abbrev AssocGradedPiece (K : Type*) [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (n : ℕ) : Type _ :=
  ↥(F n) ⧸ prevStepSubmodule F n

/-- Canonical quotient projection `F_n →ₗ[K] Gr_n(F)`. -/
def assocGradedProj {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (F : ℕ → Submodule K M) (n : ℕ) : ↥(F n) →ₗ[K] AssocGradedPiece K F n :=
  Submodule.mkQ (prevStepSubmodule F n)

/-- `D` realizes the associated graded `K`-coalgebra `Gr(M, F)` of `(M, Δ)` with respect to an
admissible coalgebra filtration `F`. -/
def IsAssocGraded {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (comul : M →ₗ[K] M ⊗[K] M) (F : ℕ → Submodule K M) (D : GradedCoalg K) : Prop :=
  IsAdmFiltration comul F ∧
  ∃ iso : (n : ℕ) → AssocGradedPiece K F n ≃ₗ[K] ↥(D.deg n),
    ∀ (k : ℕ) (x : ↥(F k)) (u : (pq : ℕ × ℕ) → ↥(F pq.1) ⊗[K] ↥(F pq.2)),
      comul x.1 = ∑ pq ∈ Finset.antidiagonal k,
        TensorProduct.map (F pq.1).subtype (F pq.2).subtype (u pq) →
      D.comul ((D.deg k).subtype (iso k (assocGradedProj F k x))) =
        ∑ pq ∈ Finset.antidiagonal k,
          TensorProduct.map
            ((D.deg pq.1).subtype.comp ((iso pq.1).toLinearMap.comp (assocGradedProj F pq.1)))
            ((D.deg pq.2).subtype.comp ((iso pq.2).toLinearMap.comp (assocGradedProj F pq.2)))
            (u pq)

/-- Bundled `K`-vector space for constructing iterated alternating tensor products. -/
structure KSpace (K : Type*) [Field K] where
  /-- Underlying type. -/
  Carrier : Type
  /-- Additive group instance. -/
  [instAddCommGroup : AddCommGroup Carrier]
  /-- `K`-module instance. -/
  [instModule : Module K Carrier]

instance instAddCommGroupKSpace {K : Type*} [Field K] (S : KSpace K) : AddCommGroup S.Carrier :=
  S.instAddCommGroup

instance instModuleKSpace {K : Type*} [Field K] (S : KSpace K) : Module K S.Carrier :=
  S.instModule

/-- Alternating tensor product summand of length `m + 1` starting with `V₁` (`false`) or `V₂`
(`true`): `V₁`, `V₂`, `V₁ ⊗ V₂`, `V₂ ⊗ V₁`, `V₁ ⊗ (V₂ ⊗ V₁)`, and so on. -/
def altSummand (K : Type*) [Field K] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] :
    Bool → ℕ → KSpace K
  | false, 0 => ⟨V₁⟩
  | true, 0 => ⟨V₂⟩
  | false, m + 1 =>
      let W := altSummand K V₁ V₂ true m
      ⟨V₁ ⊗[K] W.Carrier⟩
  | true, m + 1 =>
      let W := altSummand K V₁ V₂ false m
      ⟨V₂ ⊗[K] W.Carrier⟩

/-- Underlying space `V₁ ⊕ V₂ ⊕ (V₁ ⊗ V₂) ⊕ (V₂ ⊗ V₁) ⊕ (V₁ ⊗ V₂ ⊗ V₁) ⊕ ⋯` of `C₁ ⊓ C₂`. -/
abbrev AltProdSpace (K : Type*) [Field K] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] : Type :=
  ⨁ p : Bool × ℕ, (altSummand K V₁ V₂ p.1 p.2).Carrier

/-- Canonical inclusion of the `(b, m)` alternating summand into `AltProdSpace K V₁ V₂`. -/
noncomputable def altInj (K : Type*) [Field K] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (b : Bool) (m : ℕ) :
    (altSummand K V₁ V₂ b m).Carrier →ₗ[K] AltProdSpace K V₁ V₂ :=
  DirectSum.lof K (Bool × ℕ) (fun p => (altSummand K V₁ V₂ p.1 p.2).Carrier) (b, m)

/-- Induced linear map on each alternating tensor summand from `f₁ : W₁ →ₗ V₁`, `f₂ : W₂ →ₗ V₂`. -/
noncomputable def altSummandMap (K : Type*) [Field K]
    {W₁ W₂ V₁ V₂ : Type} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (f₁ : W₁ →ₗ[K] V₁) (f₂ : W₂ →ₗ[K] V₂) :
    (b : Bool) → (m : ℕ) →
      (altSummand K W₁ W₂ b m).Carrier →ₗ[K] (altSummand K V₁ V₂ b m).Carrier
  | false, 0 => f₁
  | true, 0 => f₂
  | false, m + 1 => TensorProduct.map f₁ (altSummandMap K f₁ f₂ true m)
  | true, m + 1 => TensorProduct.map f₂ (altSummandMap K f₁ f₂ false m)

/-- Functorial linear map `W₁ ⊓ W₂ →ₗ[K] V₁ ⊓ V₂` induced by `f₁` and `f₂`. -/
noncomputable def altProdMap (K : Type*) [Field K]
    {W₁ W₂ V₁ V₂ : Type} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (f₁ : W₁ →ₗ[K] V₁) (f₂ : W₂ →ₗ[K] V₂) :
    AltProdSpace K W₁ W₂ →ₗ[K] AltProdSpace K V₁ V₂ :=
  DirectSum.toModule K (Bool × ℕ) (AltProdSpace K V₁ V₂) fun p =>
    (altInj K V₁ V₂ p.1 p.2).comp (altSummandMap K f₁ f₂ p.1 p.2)

/-- Left-prepending an element of `V₁` to summands starting with `V₂` (zero on `V₁`-summands). -/
noncomputable def prependFirst (K : Type*) [Field K] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] :
    V₁ →ₗ[K] AltProdSpace K V₁ V₂ →ₗ[K] AltProdSpace K V₁ V₂ :=
  (DirectSum.toModule K (Bool × ℕ) (V₁ →ₗ[K] AltProdSpace K V₁ V₂) fun p =>
    Bool.rec
      (motive := fun b =>
        (altSummand K V₁ V₂ b p.2).Carrier →ₗ[K] V₁ →ₗ[K] AltProdSpace K V₁ V₂)
      0
      (((TensorProduct.mk K V₁ (altSummand K V₁ V₂ true p.2).Carrier).compr₂
        (altInj K V₁ V₂ false (p.2 + 1))).flip)
      p.1).flip

/-- Left-prepending an element of `V₂` to summands starting with `V₁` (zero on `V₂`-summands). -/
noncomputable def prependSecond (K : Type*) [Field K] (V₁ V₂ : Type)
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] :
    V₂ →ₗ[K] AltProdSpace K V₁ V₂ →ₗ[K] AltProdSpace K V₁ V₂ :=
  (DirectSum.toModule K (Bool × ℕ) (V₂ →ₗ[K] AltProdSpace K V₁ V₂) fun p =>
    Bool.rec
      (motive := fun b =>
        (altSummand K V₁ V₂ b p.2).Carrier →ₗ[K] V₂ →ₗ[K] AltProdSpace K V₁ V₂)
      (((TensorProduct.mk K V₂ (altSummand K V₁ V₂ false p.2).Carrier).compr₂
        (altInj K V₁ V₂ true (p.2 + 1))).flip)
      0
      p.1).flip

/-- Comultiplication of `C₁ ⊓ C₂` on each alternating tensor summand: sum of all cuts between
adjacent factors and all internal comultiplications `Δ₁`, `Δ₂` within single factors. -/
noncomputable def altSummandComul {K : Type*} [Field K] (C₁ C₂ : NonCounitalCoalg K) :
    (b : Bool) → (m : ℕ) →
      (altSummand K C₁.Carrier C₂.Carrier b m).Carrier →ₗ[K]
        AltProdSpace K C₁.Carrier C₂.Carrier ⊗[K] AltProdSpace K C₁.Carrier C₂.Carrier
  | false, 0 =>
      (TensorProduct.map
        (altInj K C₁.Carrier C₂.Carrier false 0)
        (altInj K C₁.Carrier C₂.Carrier false 0)).comp C₁.comul
  | true, 0 =>
      (TensorProduct.map
        (altInj K C₁.Carrier C₂.Carrier true 0)
        (altInj K C₁.Carrier C₂.Carrier true 0)).comp C₂.comul
  | false, m + 1 =>
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let ι₁ : C₁.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier false 0
      let ιW := altInj K C₁.Carrier C₂.Carrier true m
      let pr := prependFirst K C₁.Carrier C₂.Carrier
      let cut := ((TensorProduct.mk K P P).comp ι₁).compl₂ ιW
      let inHead :=
        ((LinearMap.lTensorHom (R := K) P).comp (pr.flip.comp ιW)).flip.comp
          ((ι₁.rTensor C₁.Carrier).comp C₁.comul)
      let inTail :=
        ((LinearMap.rTensorHom (R := K) P).comp pr).compl₂ (altSummandComul C₁ C₂ true m)
      TensorProduct.lift (cut + inHead + inTail)
  | true, m + 1 =>
      let P := AltProdSpace K C₁.Carrier C₂.Carrier
      let ι₂ : C₂.Carrier →ₗ[K] P := altInj K C₁.Carrier C₂.Carrier true 0
      let ιW := altInj K C₁.Carrier C₂.Carrier false m
      let pr := prependSecond K C₁.Carrier C₂.Carrier
      let cut := ((TensorProduct.mk K P P).comp ι₂).compl₂ ιW
      let inHead :=
        ((LinearMap.lTensorHom (R := K) P).comp (pr.flip.comp ιW)).flip.comp
          ((ι₂.rTensor C₂.Carrier).comp C₂.comul)
      let inTail :=
        ((LinearMap.rTensorHom (R := K) P).comp pr).compl₂ (altSummandComul C₁ C₂ false m)
      TensorProduct.lift (cut + inHead + inTail)

/-- Comultiplication on the alternating-tensor-product coalgebra `C₁ ⊓ C₂`. -/
noncomputable def altProdComul {K : Type*} [Field K] (C₁ C₂ : NonCounitalCoalg K) :
    AltProdSpace K C₁.Carrier C₂.Carrier →ₗ[K]
      AltProdSpace K C₁.Carrier C₂.Carrier ⊗[K] AltProdSpace K C₁.Carrier C₂.Carrier :=
  DirectSum.toModule K (Bool × ℕ)
    (AltProdSpace K C₁.Carrier C₂.Carrier ⊗[K] AltProdSpace K C₁.Carrier C₂.Carrier)
    fun p => altSummandComul C₁ C₂ p.1 p.2

/-- The filtration `F_k(C₁ ⊓ C₂) = ∑_{p + q = k} (F_p C₁ ⊓ F_q C₂)` specified in the problem. -/
noncomputable def prodFiltration {K : Type*} [Field K]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (F₁ : ℕ → Submodule K V₁) (F₂ : ℕ → Submodule K V₂) (k : ℕ) :
    Submodule K (AltProdSpace K V₁ V₂) :=
  ∑ pq ∈ Finset.antidiagonal k,
    LinearMap.range (altProdMap K (F₁ pq.1).subtype (F₂ pq.2).subtype)

/-- Total-degree `n` homogeneous submodule of the `(b, m)` alternating summand of `D₁ ⊓ D₂`. -/
noncomputable def altSummandDeg {K : Type*} [Field K] (D₁ D₂ : GradedCoalg K) :
    (b : Bool) → (m : ℕ) → ℕ →
      Submodule K (altSummand K D₁.Carrier D₂.Carrier b m).Carrier
  | false, 0, n => D₁.deg n
  | true, 0, n => D₂.deg n
  | false, m + 1, n =>
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map
          (D₁.deg pq.1).subtype (altSummandDeg D₁ D₂ true m pq.2).subtype)
  | true, m + 1, n =>
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map
          (D₂.deg pq.1).subtype (altSummandDeg D₁ D₂ false m pq.2).subtype)

/-- Total-degree `n` homogeneous submodule of the graded product `D₁ ⊓ D₂`. -/
noncomputable def gradedAltProdDeg {K : Type*} [Field K] (D₁ D₂ : GradedCoalg K) (n : ℕ) :
    Submodule K (AltProdSpace K D₁.Carrier D₂.Carrier) :=
  ⨆ p : Bool × ℕ,
    (altSummandDeg D₁ D₂ p.1 p.2 n).map (altInj K D₁.Carrier D₂.Carrier p.1 p.2)

/-- `P` realizes the graded product `D₁ ⊓ D₂` of two positively graded non-counital coassociative
`K`-coalgebras `D₁` and `D₂`. -/
def IsGradedAltProd {K : Type*} [Field K] (D₁ D₂ P : GradedCoalg K) : Prop :=
  ∃ e : AltProdSpace K D₁.Carrier D₂.Carrier ≃ₗ[K] P.Carrier,
    (TensorProduct.map e.toLinearMap e.toLinearMap).comp
      (altProdComul D₁.toNonCounitalCoalg D₂.toNonCounitalCoalg) =
      P.comul.comp e.toLinearMap ∧
    ∀ n : ℕ, (gradedAltProdDeg D₁ D₂ n).map e.toLinearMap = P.deg n

/-- For every field `K` and every pair of admissibly filtered non-counital coassociative
`K`-coalgebras `(C₁, F₁)` and `(C₂, F₂)`, equipping `C₁ ⊓ C₂` with the filtration
`F_k(C₁ ⊓ C₂) = ∑_{p + q = k} (F_p C₁ ⊓ F_q C₂)` yields an associated graded `K`-coalgebra
`Gr(C₁ ⊓ C₂)` isomorphic to the graded product `Gr(C₁) ⊓ Gr(C₂)`. -/
theorem main :
    ∀ (K : Type) [Field K]
      (C₁ C₂ : NonCounitalCoalg K)
      (F₁ : ℕ → Submodule K C₁.Carrier)
      (F₂ : ℕ → Submodule K C₂.Carrier)
      (D₁ D₂ P : GradedCoalg K),
      IsAssocGraded C₁.comul F₁ D₁ →
      IsAssocGraded C₂.comul F₂ D₂ →
      IsGradedAltProd D₁ D₂ P →
      ∃ G : GradedCoalg K,
        IsAssocGraded (altProdComul C₁ C₂) (prodFiltration F₁ F₂) G ∧
        Nonempty (GradedCoalgIso G P) := by
  sorry

end OMA.S_mo_328301
