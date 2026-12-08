import Mathlib

/-!
# Measuring the non-commutativity of the codifferential and pullbacks

Source: https://mathoverflow.net/questions/294369

Let `(M, g)` and `(N, h)` be smooth oriented `d`-dimensional Riemannian manifolds, `f : M → N` a
smooth map, and `1 ≤ k ≤ d`. Compare:
- **Property 1**: `δ^N ω = 0` implies `δ^M (f^* ω) = 0` for all smooth `k`-forms `ω ∈ Ω^k(N)`.
- **Property 2**: `δ_{∇^{Λ_k(f^* TN)}}(⋀^k df) = 0`, where `∇^{Λ_k(f^* TN)}` is the connection on
  `Λ_k(f^* TN)` induced by the Levi-Civita connection on `N`.

Does Property 1 imply Property 2?
-/

open Bundle
open scoped Manifold ContDiff Bundle

namespace OMA.S_mo_294369

/-- Standard `d`-dimensional Euclidean model space. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pointwise smoothness of a tangent vector field on `M` at `x`. -/
def IsSmoothVecAt (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    (X : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent ∞
    (fun z : M => (TotalSpace.mk' (Euc d) z (X z) : TangentBundle 𝓘(ℝ, Euc d) M)) x

/-- The type of differential `m`-forms on `M`. -/
abbrev ScalarForm (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M] (m : ℕ) :=
  ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ

/-- Smoothness of a differential `m`-form `α ∈ Ω^m(M)`. -/
def IsSmoothForm (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M] (m : ℕ) (α : ScalarForm d M m) : Prop :=
  ∀ (x : M) (X : Fin m → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z),
    (∀ i, IsSmoothVecAt d M (X i) x) →
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ (fun z => α z (fun i => X i z)) x

/-- Pullback `f^* α ∈ Ω^k(M)` of a differential `k`-form `α` along `f : M → N`. -/
noncomputable def pullbackForm (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [TopologicalSpace N] [ChartedSpace (Euc d) N]
    (f : M → N) {k : ℕ} (α : ScalarForm d N k) : ScalarForm d M k :=
  fun x => (α (f x)).compLinearMap
    (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x :
      TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))

/-- A Riemannian volume form specifying an orientation on a `d`-dimensional Riemannian
manifold `M`: a smooth `d`-form taking value `±1` on every orthonormal basis of each tangent
space (with positively oriented orthonormal bases those on which `vol x b = 1`). -/
def IsVolumeForm (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (vol : ScalarForm d M d) : Prop :=
  IsSmoothForm d M d vol ∧
    ∀ (x : M) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x)),
      |vol x b| = 1

/-- Wedge product `α ∧ β` of an `m`-form and an `n`-form evaluated on `d` vectors (`m + n = d`). -/
noncomputable def wedgeEval {V : Type*} [AddCommGroup V] [Module ℝ V] {m n d : ℕ}
    (h : m + n = d) (α : V [⋀^Fin m]→ₗ[ℝ] ℝ) (β : V [⋀^Fin n]→ₗ[ℝ] ℝ)
    (v : Fin d → V) : ℝ :=
  ((m.factorial * n.factorial : ℕ) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) *
      α (fun i => v (σ (Fin.cast h (Fin.castAdd n i)))) *
      β (fun j => v (σ (Fin.cast h (Fin.natAdd m j))))

/-- Riemannian inner product on alternating `m`-forms on an inner product space `V`. -/
noncomputable def formInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d m : ℕ} (b : OrthonormalBasis (Fin d) ℝ V)
    (α β : V [⋀^Fin m]→ₗ[ℝ] ℝ) : ℝ :=
  ((m.factorial : ℕ) : ℝ)⁻¹ *
    ∑ idx : Fin m → Fin d, α (fun i => b (idx i)) * β (fun i => b (idx i))

/-- The Hodge star relation `sα = ⋆ α` for `α ∈ Ω^m(M)` with respect to `vol`, characterized by
`β ∧ ⋆α = ⟨β, α⟩_g vol` for all `β ∈ Λ^m T^*_x M`. -/
def IsHodgeStar (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (vol : ScalarForm d M d) (m : ℕ)
    (α : ScalarForm d M m) (sα : ScalarForm d M (d - m)) : Prop :=
  IsSmoothForm d M (d - m) sα ∧
    ∃ h : m + (d - m) = d,
      ∀ (x : M) (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x))
        (β : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ)
        (v : Fin d → TangentSpace 𝓘(ℝ, Euc d) x),
        wedgeEval h β (sα x) v = formInner b β (α x) * vol x v

/-- The Lie-bracket sum in Cartan's invariant formula for the exterior derivative of an `m`-form
(scalar or vector-bundle-valued). -/
noncomputable def cartanBracketSum (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {F : Type*} [AddCommGroup F] [Module ℝ F] (x : M) :
    (m : ℕ) → (TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] F) →
      (Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z) → F
  | 0, _, _ => 0
  | r + 1, αx, X =>
    ∑ i : Fin (r + 1), ∑ j : Fin (r + 2),
      if (i : ℕ) < (j : ℕ) then
        ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) •
          αx (Fin.cons (VectorField.mlieBracket 𝓘(ℝ, Euc d) (X i.castSucc) (X j) x)
            (i.removeNth (j.removeNth (fun t => X t x))))
      else 0

/-- Exterior derivative relation `dα = d α` for `α ∈ Ω^m(M)` via Cartan's invariant formula. -/
def IsExtDeriv (d : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    (m : ℕ) (α : ScalarForm d M m) (dα : ScalarForm d M (m + 1)) : Prop :=
  IsSmoothForm d M (m + 1) dα ∧
    ∀ (x : M) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z),
      (∀ i, IsSmoothVecAt d M (X i) x) →
      dα x (fun i => X i x) =
        (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) *
          mvfderiv 𝓘(ℝ, Euc d) (fun z => α z (i.removeNth (fun t => X t z))) x (X i x)) +
        cartanBracketSum d M x m (α x) X

/-- Codifferential `δα = δ^M α = (-1)^{d(k+1)+1} ⋆ d ⋆ α` (the formal `L^2`-adjoint of `d`) on
`k`-forms on an oriented `d`-dimensional Riemannian manifold `(M, vol)`. -/
def IsCodifferential (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (vol : ScalarForm d M d) (k : ℕ)
    (α : ScalarForm d M k) (δα : ScalarForm d M (k - 1)) : Prop :=
  ∃ (sα : ScalarForm d M (d - k))
    (dsα : ScalarForm d M (d - k + 1))
    (sdsα : ScalarForm d M (d - (d - k + 1)))
    (hk : d - (d - k + 1) = k - 1),
    IsHodgeStar d M vol k α sα ∧
      IsExtDeriv d M (d - k) sα dsα ∧
      IsHodgeStar d M vol (d - k + 1) dsα sdsα ∧
      ∀ (x : M) (v : Fin (k - 1) → TangentSpace 𝓘(ℝ, Euc d) x),
        δα x v = ((-1 : ℝ) ^ (d * (k + 1) + 1)) * sdsα x (v ∘ Fin.cast hk)

/-- A `k`-form `α ∈ Ω^k(M)` is coclosed (`δ^M α = 0`). -/
def IsCoclosed (d : ℕ) (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M]
    [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    (vol : ScalarForm d M d) (k : ℕ) (α : ScalarForm d M k) : Prop :=
  ∃ δα : ScalarForm d M (k - 1), IsCodifferential d M vol k α δα ∧ δα = 0

/-- Property 1: `δ^N α = 0 ⇒ δ^M (f^* α) = 0` for every smooth `k`-form `α ∈ Ω^k(N)`. -/
def Property1 (d : ℕ) (M N : Type*)
    [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (volM : ScalarForm d M d) (volN : ScalarForm d N d)
    (f : M → N) (k : ℕ) : Prop :=
  ∀ α : ScalarForm d N k,
    IsSmoothForm d N k α →
    IsCoclosed d N volN k α →
    IsCoclosed d M volM k (pullbackForm d M N f α)

/-- Induced Riemannian inner product (as a bilinear pairing) on the `k`-th exterior power
`⋀[ℝ]^k V` of a real inner product space `V`, satisfying
`⟨u_1 ∧ ⋯ ∧ u_k, v_1 ∧ ⋯ ∧ v_k⟩ = det(⟨u_i, v_j⟩)`. -/
noncomputable def extPowerInnerLinear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) : ⋀[ℝ]^k V →ₗ[ℝ] Module.Dual ℝ (⋀[ℝ]^k V) :=
  (exteriorPower.pairingDual ℝ V k).comp (exteriorPower.map k (innerₛₗ ℝ))

/-- Pointwise smoothness of a section `s` of the pullback tangent bundle `f^* TN` at `x`. -/
def IsSmoothPullbackVecAt (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [TopologicalSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    (f : M → N) (s : ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d).tangent ∞
    (fun z : M => (TotalSpace.mk' (Euc d) (f z) (s z) : TangentBundle 𝓘(ℝ, Euc d) N)) x

/-- Pointwise smoothness of a section `σ` of `Λ_k(f^* TN)` at `x`. -/
def IsSmoothExtSecAt (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ)
    (σ : ∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) (x : M) : Prop :=
  ∀ s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z),
    (∀ i, IsSmoothPullbackVecAt d M N f (s i) x) →
    ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞
      (fun z => extPowerInnerLinear k (σ z) (exteriorPower.ιMulti ℝ k (fun i => s i z))) x

/-- The type of `Λ_k(f^* TN)`-valued differential `m`-forms `Ω^m(M, Λ_k(f^* TN))`. -/
abbrev BundleForm (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [TopologicalSpace N] [ChartedSpace (Euc d) N]
    (f : M → N) (k m : ℕ) :=
  ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ]
    ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))

/-- Smoothness of a bundle-valued form `Φ ∈ Ω^m(M, Λ_k(f^* TN))`. -/
def IsSmoothBundleForm (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k m : ℕ) (Φ : BundleForm d M N f k m) : Prop :=
  ∀ (x : M) (X : Fin m → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z),
    (∀ i, IsSmoothVecAt d M (X i) x) →
    IsSmoothExtSecAt d M N f k (fun z => Φ z (fun i => X i z)) x

/-- The smooth Levi-Civita connection on `N`: smooth, metric-compatible, and torsion-free. -/
def IsLeviCivita (d : ℕ) (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N]
    [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)) : Prop :=
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) 1 (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  CovariantDerivative.ContMDiffCovariantDerivative connN ∞ ∧
    connN.IsMetricCompatible ∧
    connN.torsion = 0

/-- Pullback connection `∇^{f^* TN}` on `f^* TN` induced by `connN`. -/
def IsPullbackConnection (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N)
    (connN : CovariantDerivative 𝓘(ℝ, Euc d) (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type))
    (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x)) : Prop :=
  (∀ s x X, IsSmoothPullbackVecAt d M N f s x → IsSmoothVecAt d M X x →
    IsSmoothPullbackVecAt d M N f (fun z => connF s z (X z)) x) ∧
  (∀ s₁ s₂ x, IsSmoothPullbackVecAt d M N f s₁ x → IsSmoothPullbackVecAt d M N f s₂ x →
    connF (s₁ + s₂) x = connF s₁ x + connF s₂ x) ∧
  (∀ (φ : M → ℝ) s x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x →
    IsSmoothPullbackVecAt d M N f s x →
    ∀ v, connF (fun z => φ z • s z) x v =
      (mvfderiv 𝓘(ℝ, Euc d) φ x v) • s x + φ x • connF s x v) ∧
  (∀ (Y : ∀ y : N, TangentSpace 𝓘(ℝ, Euc d) y) x, IsSmoothVecAt d N Y (f x) →
    ∀ v, connF (fun z => Y (f z)) x v =
      connN Y (f x) (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x v))

/-- Induced connection `∇^{Λ_k(f^* TN)}` on `Λ_k(f^* TN)` acting as a derivation on exterior
products of sections of `f^* TN`. -/
def IsExtPowerConnection (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ)
    (connF : (∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))
    (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ]
        ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x))) : Prop :=
  (∀ σ x X, IsSmoothExtSecAt d M N f k σ x → IsSmoothVecAt d M X x →
    IsSmoothExtSecAt d M N f k (fun z => connExt σ z (X z)) x) ∧
  (∀ σ₁ σ₂ x, IsSmoothExtSecAt d M N f k σ₁ x → IsSmoothExtSecAt d M N f k σ₂ x →
    connExt (σ₁ + σ₂) x = connExt σ₁ x + connExt σ₂ x) ∧
  (∀ (φ : M → ℝ) σ x, ContMDiffAt 𝓘(ℝ, Euc d) 𝓘(ℝ, ℝ) ∞ φ x →
    IsSmoothExtSecAt d M N f k σ x →
    ∀ v, connExt (fun z => φ z • σ z) x v =
      (mvfderiv 𝓘(ℝ, Euc d) φ x v) • σ x + φ x • connExt σ x v) ∧
  (∀ (s : Fin k → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) (f z)) x,
    (∀ i, IsSmoothPullbackVecAt d M N f (s i) x) →
    ∀ v, connExt (fun z => exteriorPower.ιMulti ℝ k (fun i => s i z)) x v =
      ∑ i : Fin k, exteriorPower.ιMulti ℝ k
        (Function.update (fun j => s j x) i (connF (s i) x v)))

/-- Bundle Hodge star `sΦ = ⋆ Φ` on `Ω^m(M, Λ_k(f^* TN))` with respect to `volM` and the induced
metric on `Λ_k(f^* TN)`. -/
def IsBundleHodgeStar (d : ℕ) (M N : Type*)
    [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (volM : ScalarForm d M d) (f : M → N) (k m : ℕ)
    (Φ : BundleForm d M N f k m) (sΦ : BundleForm d M N f k (d - m)) : Prop :=
  IsSmoothBundleForm d M N f k (d - m) sΦ ∧
    ∃ h : m + (d - m) = d,
      ∀ (x : M) (u : ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
        (b : OrthonormalBasis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Euc d) x))
        (β : TangentSpace 𝓘(ℝ, Euc d) x [⋀^Fin m]→ₗ[ℝ] ℝ)
        (v : Fin d → TangentSpace 𝓘(ℝ, Euc d) x),
        wedgeEval h β ((extPowerInnerLinear k u).compAlternatingMap (sΦ x)) v =
          formInner b β ((extPowerInnerLinear k u).compAlternatingMap (Φ x)) * volM x v

/-- Covariant exterior derivative `dΨ = d_{∇^{Λ_k(f^* TN)}} Ψ` on `Ω^m(M, Λ_k(f^* TN))`. -/
def IsCovExtDeriv (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (f : M → N) (k : ℕ)
    (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ]
        ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
    (m : ℕ) (Ψ : BundleForm d M N f k m) (dΨ : BundleForm d M N f k (m + 1)) : Prop :=
  IsSmoothBundleForm d M N f k (m + 1) dΨ ∧
    ∀ (x : M) (X : Fin (m + 1) → ∀ z : M, TangentSpace 𝓘(ℝ, Euc d) z),
      (∀ i, IsSmoothVecAt d M (X i) x) →
      dΨ x (fun i => X i x) =
        (∑ i : Fin (m + 1), ((-1 : ℝ) ^ (i : ℕ)) •
          connExt (fun z => Ψ z (i.removeNth (fun t => X t z))) x (X i x)) +
        cartanBracketSum d M x m (Ψ x) X

/-- Covariant codifferential `δΦ = δ_{∇^{Λ_k(f^* TN)}} Φ = (-1)^{d(k+1)+1} ⋆ d_∇ ⋆ Φ` (the formal
`L^2`-adjoint of `d_{∇^{Λ_k(f^* TN)}}`) on `Ω^k(M, Λ_k(f^* TN))`. -/
def IsCovCodifferential (d : ℕ) (M N : Type*)
    [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (volM : ScalarForm d M d) (f : M → N) (k : ℕ)
    (connExt : (∀ z : M, ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f z))) →
      ∀ x : M, TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ]
        ⋀[ℝ]^k (TangentSpace 𝓘(ℝ, Euc d) (f x)))
    (Φ : BundleForm d M N f k k) (δΦ : BundleForm d M N f k (k - 1)) : Prop :=
  ∃ (sΦ : BundleForm d M N f k (d - k))
    (dsΦ : BundleForm d M N f k (d - k + 1))
    (sdsΦ : BundleForm d M N f k (d - (d - k + 1)))
    (hk : d - (d - k + 1) = k - 1),
    IsBundleHodgeStar d M N volM f k k Φ sΦ ∧
      IsCovExtDeriv d M N f k connExt (d - k) sΦ dsΦ ∧
      IsBundleHodgeStar d M N volM f k (d - k + 1) dsΦ sdsΦ ∧
      ∀ (x : M) (v : Fin (k - 1) → TangentSpace 𝓘(ℝ, Euc d) x),
        δΦ x v = ((-1 : ℝ) ^ (d * (k + 1) + 1)) • sdsΦ x (v ∘ Fin.cast hk)

/-- The induced bundle-valued `k`-form `⋀^k df ∈ Ω^k(M, Λ_k(f^* TN))` sending `(v_1, …, v_k)` to
`df_x(v_1) ∧ ⋯ ∧ df_x(v_k)`. -/
noncomputable def wedgeDf (d : ℕ) (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (Euc d) M]
    [TopologicalSpace N] [ChartedSpace (Euc d) N]
    (f : M → N) (k : ℕ) : BundleForm d M N f k k :=
  fun x => (exteriorPower.ιMulti ℝ k).compLinearMap
    (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) f x :
      TangentSpace 𝓘(ℝ, Euc d) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Euc d) (f x))

/-- Property 2: `δ_{∇^{Λ_k(f^* TN)}}(⋀^k df) = 0`, where `∇^{Λ_k(f^* TN)}` is the connection on
`Λ_k(f^* TN)` induced by the Levi-Civita connection on `N`. -/
def Property2 (d : ℕ) (M N : Type*)
    [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
    [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
      (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
    (volM : ScalarForm d M d) (f : M → N) (k : ℕ) : Prop :=
  (∃ connN connF connExt δΦ,
    IsLeviCivita d N connN ∧
      IsPullbackConnection d M N f connN connF ∧
      IsExtPowerConnection d M N f k connF connExt ∧
      IsCovCodifferential d M N volM f k connExt (wedgeDf d M N f k) δΦ) ∧
  (∀ connN connF connExt δΦ,
    IsLeviCivita d N connN →
      IsPullbackConnection d M N f connN connF →
      IsExtPowerConnection d M N f k connF connExt →
      IsCovCodifferential d M N volM f k connExt (wedgeDf d M N f k) δΦ →
      δΦ = 0)

/-- For all smooth oriented `d`-dimensional Riemannian manifolds `(M, g)` and `(N, h)`, every
smooth map `f : M → N`, and every `1 ≤ k ≤ d`, does Property 1 imply Property 2? -/
theorem main :
    ∀ (d : ℕ)
      (M : Type*) [EMetricSpace M] [ChartedSpace (Euc d) M] [IsManifold 𝓘(ℝ, Euc d) ∞ M]
      [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
        (TangentSpace 𝓘(ℝ, Euc d) : M → Type)]
      [IsRiemannianManifold 𝓘(ℝ, Euc d) M]
      (N : Type*) [EMetricSpace N] [ChartedSpace (Euc d) N] [IsManifold 𝓘(ℝ, Euc d) ∞ N]
      [RiemannianBundle (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc d) ∞ (Euc d)
        (TangentSpace 𝓘(ℝ, Euc d) : N → Type)]
      [IsRiemannianManifold 𝓘(ℝ, Euc d) N]
      (volM : ScalarForm d M d), IsVolumeForm d M volM →
      ∀ (volN : ScalarForm d N d), IsVolumeForm d N volN →
      ∀ (f : M → N), ContMDiff 𝓘(ℝ, Euc d) 𝓘(ℝ, Euc d) ∞ f →
      ∀ (k : ℕ), 1 ≤ k → k ≤ d →
      Property1 d M N volM volN f k → Property2 d M N volM f k := by
  sorry

end OMA.S_mo_294369
