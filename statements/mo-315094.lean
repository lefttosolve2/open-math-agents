import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Alternating.Basic

open scoped ContDiff BigOperators Manifold Bundle
open Bundle

/-!
# Orthonormal vector fields on a Riemannian manifold

Source: https://mathoverflow.net/questions/315094

Let `(M, g)` be a smooth Riemannian manifold and equip its tangent bundle `TM` with the Sasaki
metric `g_s` induced by the Levi-Civita connection `∇` of `g`. A smooth vector field `X` on `M`
is called *orthonormal* if `X^* g_s = g`, and *generalized orthonormal* if `X^* g_s = λ g` for
some constant `λ ∈ ℝ`. The post asks two yes/no questions:
1. Does every compact Riemannian manifold of Euler characteristic zero admit a non-vanishing
   orthonormal vector field?
2. For an arbitrary Riemannian manifold `(M, g)` and a generalized orthonormal vector field `X`
   on `M` with singular set `S = {p | X p = 0}`, is the restriction of the flow of `X` to
   `M \ S` always a geodesible flow (one whose trajectories are unparametrized geodesics for
   some Riemannian metric on `M \ S`)?
-/

namespace OMA.S_mo_315094

/-- A vector field (section of the tangent bundle) on a smooth `n`-manifold `M`. -/
def VectorField (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Type _ :=
  ∀ p : M, TangentSpace (𝓡 n) p

/-- Smoothness (`C^∞`) of a vector field as a section `M → TM` of the tangent bundle. -/
def IsSmoothVF (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : VectorField n M) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
    (fun p : M => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p (X p) : TangentBundle (𝓡 n) M))

/-- Directional derivative `X(f)(p)` of a real-valued function `f` along a vector field `X`. -/
noncomputable def dirDeriv (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (X : VectorField n M) (f : M → ℝ) (p : M) : ℝ :=
  mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (X p)

/-- `Z = [X, Y]` is the Lie bracket of smooth vector fields `X` and `Y`, characterized by its
action `Z(f) = X(Y(f)) - Y(X(f))` on all smooth real-valued functions `f`. -/
def IsLieBracket (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X Y Z : VectorField n M) : Prop :=
  IsSmoothVF n Z ∧
  ∀ (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
    ∀ p : M, dirDeriv n Z f p =
      dirDeriv n X (dirDeriv n Y f) p - dirDeriv n Y (dirDeriv n X f) p

/-- A smooth Riemannian metric `g` on a smooth `n`-manifold `M`. -/
structure RiemannianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  inner : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ
  symm : ∀ (p : M) (u v : TangentSpace (𝓡 n) p), inner p u v = inner p v u
  pos : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → 0 < inner p v v
  smooth : ∀ X Y : VectorField n M, IsSmoothVF n X → IsSmoothVF n Y →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p : M => inner p (X p) (Y p))

/-- `nabla` is the Levi-Civita connection of `(M, g)`: a smooth affine connection that is
`C^∞(M)`-linear in the first slot, satisfies the Leibniz rule in the second slot, is compatible
with `g`, and is torsion-free. -/
structure IsLeviCivitaConn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (nabla : VectorField n M → VectorField n M → VectorField n M) : Prop where
  smooth : ∀ X Y, IsSmoothVF n X → IsSmoothVF n Y → IsSmoothVF n (nabla X Y)
  add_left : ∀ X₁ X₂ Y p, IsSmoothVF n X₁ → IsSmoothVF n X₂ → IsSmoothVF n Y →
    nabla (fun q => X₁ q + X₂ q) Y p = nabla X₁ Y p + nabla X₂ Y p
  smul_left : ∀ (f : M → ℝ) X Y p, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
    IsSmoothVF n X → IsSmoothVF n Y →
    nabla (fun q => f q • X q) Y p = f p • nabla X Y p
  add_right : ∀ X Y₁ Y₂ p, IsSmoothVF n X → IsSmoothVF n Y₁ → IsSmoothVF n Y₂ →
    nabla X (fun q => Y₁ q + Y₂ q) p = nabla X Y₁ p + nabla X Y₂ p
  leibniz : ∀ (f : M → ℝ) X Y p, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
    IsSmoothVF n X → IsSmoothVF n Y →
    nabla X (fun q => f q • Y q) p = dirDeriv n X f p • Y p + f p • nabla X Y p
  metric_compat : ∀ X Y Z p, IsSmoothVF n X → IsSmoothVF n Y → IsSmoothVF n Z →
    dirDeriv n X (fun q => g.inner q (Y q) (Z q)) p =
      g.inner p (nabla X Y p) (Z p) + g.inner p (Y p) (nabla X Z p)
  torsion_free : ∀ X Y, IsSmoothVF n X → IsSmoothVF n Y →
    IsLieBracket n X Y (fun p => nabla X Y p - nabla Y X p)

/-- The pullback `(X^* g_s)_p(Y_p, Z_p) = g_p(Y_p, Z_p) + g_p((∇_Y X)_p, (∇_Z X)_p)` of the
Sasaki metric `g_s` on `TM` along a vector field `X : M → TM`. -/
noncomputable def sasakiPullback (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (X Y Z : VectorField n M) (p : M) : ℝ :=
  g.inner p (Y p) (Z p) + g.inner p (nabla Y X p) (nabla Z X p)

/-- `X` is an orthonormal vector field on `(M, g)` if it is smooth and `X^* g_s = g`. -/
def IsOrthonormalVF (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (X : VectorField n M) : Prop :=
  IsSmoothVF n X ∧
  ∀ Y Z : VectorField n M, IsSmoothVF n Y → IsSmoothVF n Z →
    ∀ p : M, sasakiPullback n g nabla X Y Z p = g.inner p (Y p) (Z p)

/-- `X` is a generalized orthonormal vector field on `(M, g)` if it is smooth and
`X^* g_s = λ g` for some constant `λ ∈ ℝ`. -/
def IsGeneralizedOrthonormalVF (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (X : VectorField n M) : Prop :=
  IsSmoothVF n X ∧
  ∃ lam : ℝ, ∀ Y Z : VectorField n M, IsSmoothVF n Y → IsSmoothVF n Z →
    ∀ p : M, sasakiPullback n g nabla X Y Z p = lam * g.inner p (Y p) (Z p)

/-- Differential `k`-forms on `M` (fiberwise alternating `k`-multilinear forms on `TM`). -/
abbrev DiffForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (k : ℕ) : Type _ :=
  ∀ p : M, (TangentSpace (𝓡 n) p) [⋀^Fin k]→ₗ[ℝ] ℝ

/-- Smoothness (`C^∞`) of a differential `k`-form on `M`. -/
def IsSmoothForm (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (k : ℕ) (alpha : DiffForm n M k) : Prop :=
  ∀ Xs : Fin k → VectorField n M, (∀ i, IsSmoothVF n (Xs i)) →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun p : M => alpha p (fun i => Xs i p))

/-- Exterior derivative `dalpha` of a smooth `k`-form `alpha` (Cartan's invariant formula). -/
def IsExtDeriv (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ (k : ℕ), DiffForm n M k → DiffForm n M (k + 1) → Prop
  | 0, alpha, dalpha =>
      IsSmoothForm n 1 dalpha ∧
      ∀ X : VectorField n M, IsSmoothVF n X →
        ∀ p : M,
          dalpha p (fun _ => X p) = dirDeriv n X (fun q => alpha q Fin.elim0) p
  | k + 1, alpha, dalpha =>
      IsSmoothForm n (k + 2) dalpha ∧
      ∀ (Xs : Fin (k + 2) → VectorField n M)
        (B : Fin (k + 2) → Fin (k + 2) → VectorField n M),
        (∀ a, IsSmoothVF n (Xs a)) →
        (∀ a b, IsLieBracket n (Xs a) (Xs b) (B a b)) →
        ∀ p : M,
          dalpha p (fun a => Xs a p) =
            (∑ a : Fin (k + 2), (-1 : ℝ) ^ (a : ℕ) *
              dirDeriv n (Xs a)
                (fun q => alpha q (Fin.removeNth a (fun r => Xs r q))) p) +
            (∑ i : Fin (k + 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i ≤ j),
                (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) *
                  alpha p (Fin.cons (B i.castSucc j.succ p)
                    (Fin.removeNth i (Fin.removeNth j.succ (fun r => Xs r p)))))

/-- A smooth `k`-form `alpha` is closed if `dalpha = 0`. -/
def IsClosedForm (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (k : ℕ) (alpha : DiffForm n M k) : Prop :=
  IsSmoothForm n k alpha ∧ IsExtDeriv n k alpha 0

/-- A smooth `k`-form `alpha` is exact if `alpha = 0` (for `k = 0`) or `alpha = dη` for a smooth
`(k - 1)`-form `η` (for `k ≥ 1`). -/
def IsExactForm (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ (k : ℕ), DiffForm n M k → Prop
  | 0, alpha => alpha = 0
  | k + 1, alpha =>
      IsSmoothForm n (k + 1) alpha ∧
      ∃ η : DiffForm n M k, IsSmoothForm n k η ∧ IsExtDeriv n k η alpha

/-- The `k`-th de Rham Betti number `dim_ℝ H^k_dR(M)` equals `b`. -/
def HasBettiNumber (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (k b : ℕ) : Prop :=
  ∃ basis : Fin b → DiffForm n M k,
    (∀ i, IsClosedForm n k (basis i)) ∧
    (∀ c : Fin b → ℝ, IsExactForm n k (∑ i, c i • basis i) → ∀ i, c i = 0) ∧
    (∀ alpha : DiffForm n M k, IsClosedForm n k alpha →
      ∃ c : Fin b → ℝ, IsExactForm n k (alpha - ∑ i, c i • basis i))

/-- By de Rham's theorem, a compact smooth `n`-manifold `M` has Euler characteristic zero iff
`∑_{k = 0}^n (-1)^k dim_ℝ H^k_dR(M) = 0`. -/
def HasEulerCharZero (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    Prop :=
  ∃ b : Fin (n + 1) → ℕ,
    (∀ k : Fin (n + 1), HasBettiNumber n M (k : ℕ) (b k)) ∧
    (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) * (b k : ℤ)) = 0

/-- Restriction of a vector field on `M` to an open submanifold `U ⊆ M`. -/
def restrictVF (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (X : VectorField n M) (U : TopologicalSpace.Opens M) : VectorField n U :=
  fun q => X q.1

/-- Tangent velocity vector `η'(s) ∈ T_{η(s)} M` of a curve `η : ℝ → M`. -/
noncomputable def curveVelocity (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (η : ℝ → M) (s : ℝ) : TangentSpace (𝓡 n) (η s) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η s (1 : ℝ)

/-- Smoothness (`C^∞`) of a vector field `V` along a curve `η : ℝ → M` on `J ⊆ ℝ`. -/
def IsSmoothAlong (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (η : ℝ → M) (J : Set ℝ)
    (V : ∀ s : ℝ, TangentSpace (𝓡 n) (η s)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
    (fun s : ℝ =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (η s) (V s) :
        TangentBundle (𝓡 n) M)) J

/-- `D` is the covariant derivative operator along `η` on `J` induced by `nabla`. -/
structure IsCovariantDerivAlong (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (η : ℝ → M) (J : Set ℝ)
    (D : (∀ s : ℝ, TangentSpace (𝓡 n) (η s)) →
         (∀ s : ℝ, TangentSpace (𝓡 n) (η s))) : Prop where
  congr_on : ∀ V₁ V₂ s, s ∈ J → (∀ u ∈ J, V₁ u = V₂ u) → D V₁ s = D V₂ s
  add : ∀ V₁ V₂ s, s ∈ J → IsSmoothAlong n η J V₁ → IsSmoothAlong n η J V₂ →
    D (fun u => V₁ u + V₂ u) s = D V₁ s + D V₂ s
  leibniz : ∀ (f : ℝ → ℝ) V s, s ∈ J → ContDiffOn ℝ ∞ f J → IsSmoothAlong n η J V →
    D (fun u => f u • V u) s = deriv f s • V s + f s • D V s
  comp_vf : ∀ (Z W : VectorField n M) s, s ∈ J →
    IsSmoothVF n Z → IsSmoothVF n W → W (η s) = curveVelocity n η s →
    D (fun u => Z (η u)) s = nabla W Z (η s)

/-- `η` is a smooth geodesic of `nabla` on an open set `J ⊆ ℝ` if `D_s η'(s) = 0` on `J`. -/
def IsGeodesicOn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (η : ℝ → M) (J : Set ℝ) : Prop :=
  IsOpen J ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ η J ∧
  ∃ D : (∀ s : ℝ, TangentSpace (𝓡 n) (η s)) → (∀ s : ℝ, TangentSpace (𝓡 n) (η s)),
    IsCovariantDerivAlong n nabla η J D ∧
    ∀ s ∈ J, D (curveVelocity n η) s = 0

/-- `γ` is a smooth integral curve of `X` on a nonempty open interval `I ⊆ ℝ`. -/
def IsIntegralCurveOn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (X : VectorField n M) (γ : ℝ → M) (I : Set ℝ) : Prop :=
  IsOpen I ∧ Set.OrdConnected I ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I ∧
  ∀ t ∈ I, curveVelocity n γ t = X (γ t)

/-- A curve `γ` on `I` is an unparametrized geodesic of `nabla` if around every `t₀ ∈ I` it
admits a smooth positive-speed reparametrization `τ : J → I` making `γ ∘ τ` a geodesic. -/
def IsUnparamGeodesicOn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (nabla : VectorField n M → VectorField n M → VectorField n M)
    (γ : ℝ → M) (I : Set ℝ) : Prop :=
  ∀ t₀ ∈ I, ∃ (J : Set ℝ) (τ : ℝ → ℝ) (s₀ : ℝ),
    IsOpen J ∧ s₀ ∈ J ∧ Set.MapsTo τ J I ∧ τ s₀ = t₀ ∧
    ContDiffOn ℝ ∞ τ J ∧ (∀ s ∈ J, 0 < deriv τ s) ∧
    IsGeodesicOn n nabla (γ ∘ τ) J

/-- The flow of a nowhere-vanishing smooth vector field `Y` on `N` is geodesible if `N` admits
a smooth Riemannian metric `h` (with Levi-Civita connection `nablaH`) for which every integral
curve of `Y` is an unparametrized geodesic. -/
def IsGeodesibleFlow (n : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (Y : VectorField n N) : Prop :=
  ∃ (h : RiemannianMetric n N)
    (nablaH : VectorField n N → VectorField n N → VectorField n N),
    IsLeviCivitaConn n h nablaH ∧
    ∀ (γ : ℝ → N) (I : Set ℝ),
      IsIntegralCurveOn n Y γ I → IsUnparamGeodesicOn n nablaH γ I

/-- First question: does every compact connected smooth Riemannian manifold of positive
dimension and Euler characteristic zero admit a non-vanishing orthonormal vector field? -/
def Question1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [Nonempty M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
      HasEulerCharZero n M →
      ∀ (g : RiemannianMetric n M)
        (nabla : VectorField n M → VectorField n M → VectorField n M),
        IsLeviCivitaConn n g nabla →
        ∃ X : VectorField n M, IsOrthonormalVF n g nabla X ∧ ∀ p : M, X p ≠ 0

/-- Second question: for every smooth Riemannian manifold `(M, g)` and generalized orthonormal
vector field `X` on `M` with singular set `S = {p | X p = 0}`, is the restriction of the flow
of `X` to `M \ S` a geodesible flow? -/
def Question2 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [Nonempty M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      (g : RiemannianMetric n M)
      (nabla : VectorField n M → VectorField n M → VectorField n M),
      IsLeviCivitaConn n g nabla →
      ∀ (X : VectorField n M), IsGeneralizedOrthonormalVF n g nabla X →
        ∀ (U : TopologicalSpace.Opens M), (∀ p : M, p ∈ U ↔ X p ≠ 0) →
          IsGeodesibleFlow n (restrictVF n X U)

theorem main : Question1 ∨ Question2 := by
  sorry

end OMA.S_mo_315094
