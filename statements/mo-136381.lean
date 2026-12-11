import Mathlib

/-!
# Product of Fixed points and kernel of Frobenius morphism

Source: https://mathoverflow.net/questions/136381
-/

namespace OMA.S_mo_136381

open scoped TensorProduct

universe u

/-- A `k`-algebra automorphism of a `k`-bialgebra `C` is a bialgebra automorphism if it
commutes with the counit and comultiplication. -/
def IsBialgAut {k C : Type u} [CommRing k] [CommRing C] [Bialgebra k C]
    (e : C ≃ₐ[k] C) : Prop :=
  Coalgebra.counit (R := k) ∘ₗ e.toLinearMap = Coalgebra.counit (R := k) ∧
  TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ Coalgebra.comul (R := k) =
    Coalgebra.comul (R := k) ∘ₗ e.toLinearMap

/-- A right comodule over a `k`-bialgebra `C` (equivalently, a rational representation of
the affine group scheme `Spec C`). -/
structure Comod (k C V : Type u) [Field k] [CommRing C] [Bialgebra k C]
    [AddCommGroup V] [Module k V] where
  ρ : V →ₗ[k] V ⊗[k] C
  coassoc :
    TensorProduct.assoc k V C C ∘ₗ ρ.rTensor C ∘ₗ ρ =
      (Coalgebra.comul (R := k)).lTensor V ∘ₗ ρ
  counit :
    (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor V ∘ₗ ρ =
      LinearMap.id

/-- A `k`-subspace `W` of a right `C`-comodule is a subcomodule if `ρ(W) ⊆ W ⊗ C`. -/
def IsSubcomod {k C V : Type u} [Field k] [CommRing C] [Bialgebra k C]
    [AddCommGroup V] [Module k V] (L : Comod k C V) (W : Submodule k V) : Prop :=
  ∀ v ∈ W, L.ρ v ∈ LinearMap.range (W.subtype.rTensor C)

/-- A right `C`-comodule is simple (irreducible) if it is nonzero and has no proper nonzero
subcomodules. -/
def IsSimpleComod {k C V : Type u} [Field k] [CommRing C] [Bialgebra k C]
    [AddCommGroup V] [Module k V] (L : Comod k C V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, IsSubcomod L W → W = ⊥ ∨ W = ⊤

/-- A `C`-comodule isomorphism between two right `C`-comodules. -/
structure ComodEquiv {k C V₁ V₂ : Type u} [Field k] [CommRing C] [Bialgebra k C]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (L₁ : Comod k C V₁) (L₂ : Comod k C V₂) where
  toLinearEquiv : V₁ ≃ₗ[k] V₂
  map_ρ : toLinearEquiv.toLinearMap.rTensor C ∘ₗ L₁.ρ = L₂.ρ ∘ₗ toLinearEquiv.toLinearMap

/-- A linear representation of a group `Γ` over `k` is simple if it is nonzero and has no
proper nonzero `Γ`-invariant subspaces. -/
def IsSimpleGrpRep {k Γ M : Type u} [Field k] [Group Γ] [AddCommGroup M] [Module k M]
    (τ : Γ →* (M ≃ₗ[k] M)) : Prop :=
  Nontrivial M ∧
    ∀ W : Submodule k M, (∀ (g : Γ), ∀ m ∈ W, τ g m ∈ W) → W = ⊥ ∨ W = ⊤

/-- A `Γ`-equivariant linear isomorphism between two representations of `Γ`. -/
structure GrpRepEquiv {k Γ M₁ M₂ : Type u} [Field k] [Group Γ]
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
    (τ₁ : Γ →* (M₁ ≃ₗ[k] M₁)) (τ₂ : Γ →* (M₂ ≃ₗ[k] M₂)) where
  toLinearEquiv : M₁ ≃ₗ[k] M₂
  map_act : ∀ (g : Γ) (m : M₁), toLinearEquiv (τ₁ g m) = τ₂ g (toLinearEquiv m)

/-- A representation of the semidirect product group scheme `H = Γ ⋊ Spec C`, where `Γ` acts
on `C` by bialgebra automorphisms `α`. -/
structure HRep (k C Γ V : Type u) [Field k] [CommRing C] [Bialgebra k C] [Group Γ]
    [AddCommGroup V] [Module k V] (α : Γ →* (C ≃ₐ[k] C)) extends Comod k C V where
  σ : Γ →* (V ≃ₗ[k] V)
  compat : ∀ g : Γ,
    ρ ∘ₗ (σ g).toLinearMap =
      TensorProduct.map (σ g).toLinearMap (α g).toLinearMap ∘ₗ ρ

/-- A `k`-subspace `W` is an `H`-subrepresentation if it is both a `C`-subcomodule and
`Γ`-invariant. -/
def IsSubHRep {k C Γ V : Type u} [Field k] [CommRing C] [Bialgebra k C] [Group Γ]
    [AddCommGroup V] [Module k V] {α : Γ →* (C ≃ₐ[k] C)}
    (H : HRep k C Γ V α) (W : Submodule k V) : Prop :=
  IsSubcomod H.toComod W ∧ ∀ (g : Γ), ∀ v ∈ W, H.σ g v ∈ W

/-- An `H`-representation is simple (irreducible) if it is nonzero and has no proper nonzero
`H`-subrepresentations. -/
def IsSimpleHRep {k C Γ V : Type u} [Field k] [CommRing C] [Bialgebra k C] [Group Γ]
    [AddCommGroup V] [Module k V] {α : Γ →* (C ≃ₐ[k] C)}
    (H : HRep k C Γ V α) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, IsSubHRep H W → W = ⊥ ∨ W = ⊤

/-- An isomorphism of representations of `H = Γ ⋊ Spec C`. -/
structure HRepEquiv {k C Γ V₁ V₂ : Type u} [Field k] [CommRing C] [Bialgebra k C] [Group Γ]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {α : Γ →* (C ≃ₐ[k] C)} (H₁ : HRep k C Γ V₁ α) (H₂ : HRep k C Γ V₂ α) where
  toLinearEquiv : V₁ ≃ₗ[k] V₂
  map_ρ : toLinearEquiv.toLinearMap.rTensor C ∘ₗ H₁.ρ = H₂.ρ ∘ₗ toLinearEquiv.toLinearMap
  map_σ : ∀ (g : Γ) (v : V₁), toLinearEquiv (H₁.σ g v) = H₂.σ g (toLinearEquiv v)

/-- The right `C`-comodule structure map on `V ⊗[k] M` with `C` acting on `V` and trivially
on `M`. -/
def tensorInfComodMap {k C V M : Type u} [Field k] [CommRing C] [Module k C]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    (ρ : V →ₗ[k] V ⊗[k] C) : V ⊗[k] M →ₗ[k] (V ⊗[k] M) ⊗[k] C :=
  (TensorProduct.assoc k V M C).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k C M).toLinearMap.lTensor V ∘ₗ
    (TensorProduct.assoc k V C M).toLinearMap ∘ₗ
    ρ.rTensor M

/-- `H` is the tensor-product representation `L ⊗_k Inf(τ)` of `Γ ⋊ Spec C`, where `Spec C`
acts on `L` (trivially on `M`) and `Γ` acts diagonally via `L.σ` and `τ`. -/
def IsTensorInf {k C Γ V M : Type u} [Field k] [CommRing C] [Bialgebra k C] [Group Γ]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    {α : Γ →* (C ≃ₐ[k] C)} (L : HRep k C Γ V α) (τ : Γ →* (M ≃ₗ[k] M))
    (H : HRep k C Γ (V ⊗[k] M) α) : Prop :=
  H.ρ = tensorInfComodMap L.ρ ∧
  ∀ g : Γ, H.σ g = TensorProduct.congr (L.σ g) (τ g)

/-- Functor-of-points condition for membership in the `r'`-th Frobenius kernel `(SL₂)_{r'}`
over a commutative `k`-algebra `R` of characteristic `p`. -/
def InFrobKerSL2 (p r' : ℕ) {R : Type u} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) : Prop :=
  ∀ i j : Fin 2, M.1 i j ^ (p ^ r') = (1 : Matrix (Fin 2) (Fin 2) R) i j

/-- Functor-of-points condition for membership in the `r`-th Frobenius fixed-point subgroup
scheme `SL₂^{F^r}` over a commutative `k`-algebra `R` of characteristic `p`. -/
def InFixedSL2 (p r : ℕ) {R : Type u} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 2) R) : Prop :=
  ∀ i j : Fin 2, M.1 i j ^ (p ^ r) = M.1 i j

/-- A rational representation of the algebraic group `SL₂` over `k`, given as a natural
action of `SL₂(R)` on `R ⊗[k] V` for every commutative `k`-algebra `R`. -/
structure SL2Rep (k V : Type u) [Field k] [AddCommGroup V] [Module k V] where
  act : ∀ (R : Type u) [CommRing R] [Algebra k R],
    Matrix.SpecialLinearGroup (Fin 2) R →* ((R ⊗[k] V) ≃ₗ[R] (R ⊗[k] V))
  naturality : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : Matrix.SpecialLinearGroup (Fin 2) R) (r : R) (v : V),
    TensorProduct.map f.toLinearMap (LinearMap.id : V →ₗ[k] V) (act R g (r ⊗ₜ[k] v)) =
      act S (Matrix.SpecialLinearGroup.map f.toRingHom g) (f r ⊗ₜ[k] v)

/-- Invariance of a `k`-subspace `W` under the Frobenius kernel `(SL₂)_{r'}`. -/
def IsFrobKerInvariant {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (p r' : ℕ) (Grep : SL2Rep k V) (W : Submodule k V) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (u : Matrix.SpecialLinearGroup (Fin 2) R),
    InFrobKerSL2 p r' u →
    ∀ w : R ⊗[k] W, Grep.act R u (W.subtype.lTensor R w) ∈ LinearMap.range (W.subtype.lTensor R)

/-- Invariance of a `k`-subspace `W` under the Frobenius fixed-point subgroup scheme
`SL₂^{F^r}`. -/
def IsFixedInvariant {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (p r : ℕ) (Grep : SL2Rep k V) (W : Submodule k V) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Matrix.SpecialLinearGroup (Fin 2) R),
    InFixedSL2 p r g →
    ∀ w : R ⊗[k] W, Grep.act R g (W.subtype.lTensor R w) ∈ LinearMap.range (W.subtype.lTensor R)

/-- Invariance of a `k`-subspace `W` under the semidirect product subgroup scheme
`H = SL₂^{F^r} ⋊ (SL₂)_{r'}` inside `SL₂`. -/
def IsSemidirectInvariant {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (p r r' : ℕ) (Grep : SL2Rep k V) (W : Submodule k V) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R]
    (g u : Matrix.SpecialLinearGroup (Fin 2) R),
    InFixedSL2 p r g → InFrobKerSL2 p r' u →
    ∀ w : R ⊗[k] W,
      Grep.act R (g * u) (W.subtype.lTensor R w) ∈ LinearMap.range (W.subtype.lTensor R)

theorem main :
  (∀ (k C Γ : Type u) [Field k] [IsAlgClosed k] [CommRing C] [Bialgebra k C] [Group Γ]
      (α : Γ →* (C ≃ₐ[k] C)), (∀ g, IsBialgAut (α g)) →
    -- (1a) Every `L ⊗_k Inf(M)` exists and is a simple `H`-module
    (∀ (V M : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        [AddCommGroup M] [Module k M] [Module.Finite k M]
        (L : HRep k C Γ V α) (τ : Γ →* (M ≃ₗ[k] M)),
      (∃ H : HRep k C Γ (V ⊗[k] M) α, IsTensorInf L τ H) ∧
      (IsSimpleComod L.toComod → IsSimpleGrpRep τ →
        ∀ H : HRep k C Γ (V ⊗[k] M) α, IsTensorInf L τ H → IsSimpleHRep H)) ∧
    -- (1b) Completeness: every simple `H`-module containing a `C`-subcomodule `L`
    -- extending to `H` is isomorphic to `L ⊗_k Inf(M)` for a simple `Γ`-module `M`
    (∀ (V V' : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        [AddCommGroup V'] [Module k V'] [Module.Finite k V']
        (L : HRep k C Γ V α) (U : HRep k C Γ V' α),
      IsSimpleComod L.toComod → IsSimpleHRep U →
      (∃ f : V →ₗ[k] V', f ≠ 0 ∧ f.rTensor C ∘ₗ L.ρ = U.ρ ∘ₗ f) →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Module.Finite k M)
        (τ : Γ →* (M ≃ₗ[k] M)) (H : HRep k C Γ (V ⊗[k] M) α),
        IsSimpleGrpRep τ ∧ IsTensorInf L τ H ∧ Nonempty (HRepEquiv H U)) ∧
    -- (1c) Uniqueness of `(L, M)`
    (∀ (V₁ V₂ M₁ M₂ : Type u)
        [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
        [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
        [AddCommGroup M₁] [Module k M₁] [Module.Finite k M₁]
        [AddCommGroup M₂] [Module k M₂] [Module.Finite k M₂]
        (L₁ : HRep k C Γ V₁ α) (L₂ : HRep k C Γ V₂ α)
        (τ₁ : Γ →* (M₁ ≃ₗ[k] M₁)) (τ₂ : Γ →* (M₂ ≃ₗ[k] M₂))
        (H₁ : HRep k C Γ (V₁ ⊗[k] M₁) α) (H₂ : HRep k C Γ (V₂ ⊗[k] M₂) α),
      IsSimpleComod L₁.toComod → IsSimpleComod L₂.toComod →
      IsSimpleGrpRep τ₁ → IsSimpleGrpRep τ₂ →
      IsTensorInf L₁ τ₁ H₁ → IsTensorInf L₂ τ₂ H₂ →
      Nonempty (HRepEquiv H₁ H₂) → Nonempty (ComodEquiv L₁.toComod L₂.toComod)) ∧
    (∀ (V M₁ M₂ : Type u)
        [AddCommGroup V] [Module k V] [Module.Finite k V]
        [AddCommGroup M₁] [Module k M₁] [Module.Finite k M₁]
        [AddCommGroup M₂] [Module k M₂] [Module.Finite k M₂]
        (L : HRep k C Γ V α)
        (τ₁ : Γ →* (M₁ ≃ₗ[k] M₁)) (τ₂ : Γ →* (M₂ ≃ₗ[k] M₂))
        (H₁ : HRep k C Γ (V ⊗[k] M₁) α) (H₂ : HRep k C Γ (V ⊗[k] M₂) α),
      IsSimpleComod L.toComod →
      IsSimpleGrpRep τ₁ → IsSimpleGrpRep τ₂ →
      IsTensorInf L τ₁ H₁ → IsTensorInf L τ₂ H₂ →
      Nonempty (HRepEquiv H₁ H₂) → Nonempty (GrpRepEquiv τ₁ τ₂))) ∧
  -- Part 2: Concrete affirmative answer for `G = SL₂` in characteristic `p > 0`, all `r, r' ≥ 1`
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ), Nat.Prime p → CharP k p →
    ∀ (r r' : ℕ), 1 ≤ r → 1 ≤ r' →
      -- (2a) `SL₂^{F^r}` normalizes `(SL₂)_{r'}` and they intersect trivially on all `R`-points
      (∀ (R : Type u) [CommRing R] [Algebra k R]
          (g u : Matrix.SpecialLinearGroup (Fin 2) R),
        (InFrobKerSL2 p r' u → InFrobKerSL2 p r' (g * u * g⁻¹)) ∧
        (InFixedSL2 p r u → InFrobKerSL2 p r' u → u = 1)) ∧
      -- (2b) There exists a finite-dimensional rational `SL₂`-representation whose restriction
      -- to `H = SL₂^{F^r} ⋊ (SL₂)_{r'}` is irreducible on `H`, yet reducible on both `(SL₂)_{r'}`
      -- and `SL₂^{F^r}`
      (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
          (Grep : SL2Rep k V),
        Nontrivial V ∧
        (∀ W : Submodule k V, IsSemidirectInvariant p r r' Grep W → W = ⊥ ∨ W = ⊤) ∧
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFrobKerInvariant p r' Grep W) ∧
        (∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFixedInvariant p r Grep W)))
 := by
  sorry

end OMA.S_mo_136381
