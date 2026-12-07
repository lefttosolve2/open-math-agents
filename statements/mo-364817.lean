import Mathlib

/-!
# Questions related to compact complex curves, symmetric products and linear independence

Source: https://mathoverflow.net/questions/364817

For a compact complex curve `X` (a compact connected `1`-dimensional complex manifold), a very
ample holomorphic line bundle `L` over `X`, and an integer `n ≥ 2` (written `n = d + 1` with
`d ≥ 1` so `n - 1 = d`):

* `SymProd X d` is the `d`-fold symmetric product `X^d / S_d` with its quotient topology and
  canonical `d`-dimensional complex manifold structure (`IsSymComplexManifold`), and `Sym^d(L)` is
  the holomorphic line bundle on `SymProd X d` descended from the external tensor product
  `⨂_i pr_i^* L` on `X^d` (`IsSymLineBundle`).
* **Question 1**: Is `Sym^{n-1}(L)` very ample on `Sym^{n-1} X`?
* **Question 2**: Letting `f : Sym^{n-1} X → ℙ(H^0(Sym^{n-1} X, Sym^{n-1} L)^*)` be the induced
  holomorphic projective embedding, for any `z = (z_1, ..., z_n) ∈ C_n(X)` of `n` distinct points
  on `X`, are `f(p_1), ..., f(p_n)` linearly independent in projective space, where
  `p_i = [(z_1, ..., ẑ_i, ..., z_n)]`?
* **Modified Question 2**: Are `f(p_1), ..., f(p_n)` also linearly independent when instead
  `p_i = [(z_i, ..., z_i)]` in `Sym^{n-1} X`?
-/

namespace OMA.S_mo_364817

open Bundle Topology
open scoped Manifold

/-- The `S_d`-orbit equivalence relation on `X^d = (Fin d → X)`. -/
def symPermSetoid (X : Type*) (d : ℕ) : Setoid (Fin d → X) where
  r x y := ∃ σ : Equiv.Perm (Fin d), x ∘ σ = y
  iseqv :=
    ⟨fun _ => ⟨Equiv.refl _, rfl⟩,
     fun ⟨σ, h⟩ => ⟨σ.symm, funext fun i =>
       (congrFun h (σ.symm i)).symm.trans (congrArg _ (σ.apply_symm_apply i))⟩,
     fun ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨τ.trans σ, funext fun i =>
       (congrFun h₁ (τ i)).trans (congrFun h₂ i)⟩⟩

/-- The `d`-th symmetric product `Sym^d X = X^d / S_d`, carrying the quotient topology. -/
abbrev SymProd (X : Type*) (d : ℕ) : Type _ :=
  Quotient (symPermSetoid X d)

/-- The quotient projection `X^d → Sym^d X`, `x ↦ [x]`. -/
def symQuot {X : Type*} (d : ℕ) (x : Fin d → X) : SymProd X d :=
  Quotient.mk (symPermSetoid X d) x

/-- A function `g : X^d → ℂ` is holomorphic on `W ⊆ X^d` in the product complex structure. -/
def IsProductHolomorphicOn (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    {d : ℕ} (W : Set (Fin d → X)) (g : (Fin d → X) → ℂ) : Prop :=
  ∀ x ∈ W, ContDiffAt ℂ ⊤
    (fun w : Fin d → ℂ => g (fun i => (chartAt ℂ (x i)).symm (w i)))
    (fun i => chartAt ℂ (x i) (x i))

/-- A `ChartedSpace (Fin d → ℂ)` structure on `Sym^d X` is the canonical complex quotient
structure of `X^d / S_d` if `Sym^d X` is a `d`-dimensional complex manifold whose local
holomorphic functions on open subsets are precisely those pulling back to holomorphic functions on
`X^d`. -/
def IsSymComplexManifold (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (d : ℕ)
    [ChartedSpace (Fin d → ℂ) (SymProd X d)] : Prop :=
  IsManifold 𝓘(ℂ, Fin d → ℂ) ⊤ (SymProd X d) ∧
    ∀ U : Set (SymProd X d), IsOpen U → ∀ g : SymProd X d → ℂ,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ g U ↔
        IsProductHolomorphicOn X (symQuot d ⁻¹' U) (g ∘ symQuot d)

/-- A holomorphic line bundle `L` is basepoint-free if for every point `x` some global holomorphic
section is nonzero at `x`. -/
def IsBasepointFree (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] : Prop :=
  ∀ x : M, ∃ s : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L, s x ≠ 0

/-- Evaluation of global holomorphic sections of `L` at `x` (via the canonical trivialization at
`x`), as a linear functional in `H^0(M, L)^*`. -/
noncomputable def sectionEvalDual (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (x : M) : Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) :=
  ((trivializationAt ℂ L x).linearEquivAt ℂ x
    (mem_baseSet_trivializationAt ℂ L x)).toLinearMap.comp
    ({ toFun := fun s => s x
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L →ₗ[ℂ] L x)

/-- The canonical Kodaira map `f : M → ℙ(H^0(M, L)^*)` sending `x ∈ M` to the projective class of
evaluation at `x` (independent of local trivialization). -/
noncomputable def kodairaMap (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (hbp : IsBasepointFree E L) (x : M) :
    Projectivization ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)) :=
  Projectivization.mk ℂ (sectionEvalDual E L x) fun h0 =>
    (hbp x).elim fun s hs =>
      hs (((trivializationAt ℂ L x).linearEquivAt ℂ x
        (mem_baseSet_trivializationAt ℂ L x)).map_eq_zero_iff.mp (LinearMap.congr_fun h0 s))

/-- The inhomogeneous coordinate map `M → (ι → ℂ)` of `f : M → ℙ(W)` in the standard affine
projective chart `{[w] : b.repr w i₀ ≠ 0}` for a `ℂ`-basis `b` of `W` and index `i₀ : ι`. -/
noncomputable def projAffineChart {M W ι : Type*} [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis ι ℂ W) (i₀ : ι) (f : M → Projectivization ℂ W) (y : M) : ι → ℂ :=
  (b.repr (f y).rep i₀)⁻¹ • (b.repr (f y).rep : ι → ℂ)

/-- A map `f : M → ℙ(W)` from a complex manifold into complex projective space (with its canonical
quotient topology from `(W \ {0}, moduleTopology ℂ W)`) is a holomorphic embedding if it is a
closed topological embedding and, in every standard affine projective chart around `f(x)`, is
holomorphic at `x` with injective complex differential at `x`. -/
def IsHolomorphicEmbedding (E : Type*) {M W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [AddCommGroup W] [Module ℂ W]
    (f : M → Projectivization ℂ W) : Prop :=
  @Topology.IsClosedEmbedding M (Projectivization ℂ W) _
    (@instTopologicalSpaceQuotient {v : W // v ≠ 0} (projectivizationSetoid ℂ W)
      (@instTopologicalSpaceSubtype W (· ≠ 0) (moduleTopology ℂ W))) f ∧
    ∀ (k : ℕ) (b : Module.Basis (Fin k) ℂ W) (x : M) (i₀ : Fin k),
      b.repr (f x).rep i₀ ≠ 0 →
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin k → ℂ) ⊤ (projAffineChart b i₀ f) x ∧
        Function.Injective
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin k → ℂ) (projAffineChart b i₀ f) x)

/-- A holomorphic line bundle `L` over a complex manifold `M` is very ample if `H^0(M, L)` is
finite-dimensional, `L` is basepoint-free, and the canonical Kodaira map `M → ℙ(H^0(M, L)^*)` is
a holomorphic embedding. -/
def IsVeryAmple (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, E)] : Prop :=
  FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) ∧
    ∃ hbp : IsBasepointFree E L, IsHolomorphicEmbedding E (kodairaMap E L hbp)

/-- Scalar coordinate of a section `S` of the external tensor product `⨂_i pr_i^* L` on `X^d` in
the product of canonical trivializations centered at `x₀ ∈ X^d`. -/
noncomputable def boxTensorCoord {X : Type*} [TopologicalSpace X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    {d : ℕ} (x₀ : Fin d → X)
    (S : ∀ x : Fin d → X, PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (x : Fin d → X) : ℂ :=
  PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ))
    (PiTensorProduct.map
      (fun i : Fin d => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)).toLinearMap)
      (S x))

/-- A section `S` of `⨂_i pr_i^* L` over `X^d` is holomorphic on `W ⊆ X^d`. -/
def IsBoxHolomorphicOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    {d : ℕ} (W : Set (Fin d → X))
    (S : ∀ x : Fin d → X, PiTensorProduct ℂ (fun i : Fin d => L (x i))) : Prop :=
  ∀ x₀ ∈ W, IsProductHolomorphicOn X {x₀} (boxTensorCoord L x₀ S)

/-- A holomorphic line bundle `SL` on `Sym^d X` is the symmetric-product descent `Sym^d(L)` of
`⨂_i pr_i^* L` if its pullback along `symQuot d : X^d → Sym^d X` is `S_d`-equivariantly and
holomorphically isomorphic to `⨂_i pr_i^* L`. -/
def IsSymLineBundle {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL] : Prop :=
  ContMDiffVectorBundle ⊤ ℂ SL 𝓘(ℂ, Fin d → ℂ) ∧
    ∃ φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)),
      (∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
        φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
          (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
          PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v)) ∧
      (∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
        ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
          (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
          IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))

/-- The configuration space `C_n(X)` of `n` ordered distinct points on `X`. -/
def ConfigSpace (X : Type*) (n : ℕ) : Set (Fin n → X) :=
  {z | Function.Injective z}

/-- Leave-one-out point `p_i = [(z_1, ..., ẑ_i, ..., z_n)] ∈ Sym^{n-1} X` for `z ∈ C_n(X)`. -/
def leaveOneOutPoint {X : Type*} {d : ℕ} (z : Fin (d + 1) → X) (i : Fin (d + 1)) :
    SymProd X d :=
  symQuot d (fun j : Fin d => z (i.succAbove j))

/-- Modified diagonal point `p_i = [(z_i, ..., z_i)] ∈ Sym^{n-1} X` for `z ∈ C_n(X)`. -/
def diagonalPoint {X : Type*} {d : ℕ} (z : Fin (d + 1) → X) (i : Fin (d + 1)) :
    SymProd X d :=
  symQuot d (fun _ : Fin d => z i)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X]
      (L : X → Type) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
      [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
      [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)],
      IsVeryAmple ℂ L →
      ∀ (d : ℕ), 1 ≤ d →
        (∃ (hCS : ChartedSpace (Fin d → ℂ) (SymProd X d)),
          letI := hCS
          IsSymComplexManifold X d ∧
          ∃ (SL : SymProd X d → Type) (hTF : ∀ p, TopologicalSpace (SL p))
            (hAG : ∀ p, AddCommGroup (SL p)) (hM : ∀ p, Module ℂ (SL p))
            (hTS : TopologicalSpace (TotalSpace ℂ SL)),
            letI := hTF; letI := hAG; letI := hM; letI := hTS
            ∃ (hFB : FiberBundle ℂ SL),
              letI := hFB
              ∃ (hVB : VectorBundle ℂ ℂ SL),
                letI := hVB
                IsSymLineBundle L d SL) ∧
        (∀ [ChartedSpace (Fin d → ℂ) (SymProd X d)],
          IsSymComplexManifold X d →
          ∀ (SL : SymProd X d → Type) [∀ p, TopologicalSpace (SL p)]
            [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
            [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
            [ContMDiffVectorBundle ⊤ ℂ SL 𝓘(ℂ, Fin d → ℂ)],
            IsSymLineBundle L d SL →
            IsVeryAmple (Fin d → ℂ) SL ∧
              ∃ hbp : IsBasepointFree (Fin d → ℂ) SL,
                IsHolomorphicEmbedding (Fin d → ℂ) (kodairaMap (Fin d → ℂ) SL hbp) ∧
                (∀ z ∈ ConfigSpace X (d + 1),
                  Projectivization.Independent
                    fun i : Fin (d + 1) =>
                      kodairaMap (Fin d → ℂ) SL hbp (leaveOneOutPoint z i)) ∧
                (∀ z ∈ ConfigSpace X (d + 1),
                  Projectivization.Independent
                    fun i : Fin (d + 1) =>
                      kodairaMap (Fin d → ℂ) SL hbp (diagonalPoint z i))) := by
  sorry

end OMA.S_mo_364817
