import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

open Bundle
open scoped Manifold

/-!
# Is it always possible to find a conjugate optical function?

Title: Is it always possible to find a conjugate optical function?
Author: Chris
Source: https://mathoverflow.net/questions/456561
Asked: 2023-10-16

Given an optical function `u` (a smooth function with nowhere-vanishing null gradient) defined on
an open subset of a globally hyperbolic spacetime `(M, g)`, does there always exist a conjugate
optical function `v`, meaning an optical function `v` on the same domain satisfying
`g(nabla v, nabla u) < 0` everywhere?

We formalize a spacetime of dimension `n + 1` (`n >= 1`) as a connected, Hausdorff,
second-countable smooth (`C^∞`) manifold `M` equipped with a smooth symmetric `(0, 2)`-tensor
field `g` of Lorentzian signature `(-, +, ..., +)` and a smooth timelike vector field `τ` giving
a time orientation; global hyperbolicity is formalized via existence of a Cauchy hypersurface (a
closed subset met once by every inextendible piecewise-`C^1` future-directed causal curve).
-/

namespace OMA.S_mo_456561

/-- A tangent vector field on a `d`-dimensional manifold `M`. -/
def VectorField (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Type _ :=
  (p : M) → TangentSpace (𝓡 d) p

/-- Smoothness (`C^∞`) of a vector field on a subset `V` of `M`. -/
def IsSmoothVectorFieldOn (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M]
    (V : Set M) (X : VectorField d M) : Prop :=
  ContMDiffOn (𝓡 d) (𝓡 d).tangent (⊤ : ℕ∞)
    (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 d) M)) V

/-- A fiberwise bilinear `(0, 2)`-tensor field on a `d`-dimensional manifold `M`. -/
def TensorField02 (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Type _ :=
  (p : M) → TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace (𝓡 d) p →ₗ[ℝ] ℝ

/-- A smooth Lorentzian metric on an `(n + 1)`-dimensional manifold `M` of signature
`(-, +, ..., +)` (one negative square and `n` positive squares on each tangent space). -/
def IsLorentzianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) (⊤ : ℕ∞) M]
    (g : TensorField02 (n + 1) M) : Prop :=
  (∀ (V : Set M), IsOpen V → ∀ (X Y : VectorField (n + 1) M),
    IsSmoothVectorFieldOn (n + 1) M V X → IsSmoothVectorFieldOn (n + 1) M V Y →
      ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ) (⊤ : ℕ∞) (fun p => g p (X p) (Y p)) V) ∧
  (∀ (p : M) (v w : TangentSpace (𝓡 (n + 1)) p), g p v w = g p w v) ∧
  (∀ p : M, ∃ e : TangentSpace (𝓡 (n + 1)) p ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
    ∀ v : TangentSpace (𝓡 (n + 1)) p,
      g p v v = -(e v 0) ^ 2 + ∑ i : Fin n, (e v i.succ) ^ 2)

/-- A time orientation on `(M, g)`: a globally defined smooth timelike vector field `τ`. -/
def IsTimeOrientation (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M]
    (g : TensorField02 d M) (τ : VectorField d M) : Prop :=
  IsSmoothVectorFieldOn d M Set.univ τ ∧ ∀ p : M, g p (τ p) (τ p) < 0

/-- A tangent vector `v ∈ T_p M` is future-directed causal if it is nonzero, satisfies
`g_p(v, v) ≤ 0`, and lies in the future causal cone determined by `τ` (`g_p(v, τ_p) < 0`). -/
def IsFutureCausalVector (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (τ : VectorField d M)
    (p : M) (v : TangentSpace (𝓡 d) p) : Prop :=
  v ≠ 0 ∧ g p v v ≤ 0 ∧ g p v (τ p) < 0

/-- A piecewise-`C^1` future-directed causal curve `γ : ℝ → M` (reparametrizing any nonempty open
parameter interval via an orientation-preserving diffeomorphism with `ℝ`). -/
def IsFutureCausalCurve (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (τ : VectorField d M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧
    ∀ a b : ℝ, a < b →
      ∃ F : Finset ℝ,
        ContMDiffOn 𝓘(ℝ) (𝓡 d) 1 γ (Set.Ioo a b \ (F : Set ℝ)) ∧
        ∀ t ∈ Set.Ioo a b \ (F : Set ℝ),
          IsFutureCausalVector d M g τ (γ t) (mfderiv 𝓘(ℝ) (𝓡 d) γ t (1 : ℝ))

/-- A curve `γ : ℝ → M` is inextendible if it converges neither as `t → +∞` nor as `t → -∞`. -/
def IsInextendible {M : Type*} [TopologicalSpace M] (γ : ℝ → M) : Prop :=
  (∀ p : M, ¬ Filter.Tendsto γ Filter.atTop (nhds p)) ∧
  (∀ p : M, ¬ Filter.Tendsto γ Filter.atBot (nhds p))

/-- A Cauchy hypersurface in `(M, g, τ)`: a closed subset met at a unique parameter value by every
inextendible piecewise-`C^1` future-directed causal curve. -/
def IsCauchyHypersurface (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (τ : VectorField d M) (S : Set M) : Prop :=
  IsClosed S ∧
    ∀ γ : ℝ → M, IsFutureCausalCurve d M g τ γ → IsInextendible γ → ∃! t : ℝ, γ t ∈ S

/-- A time-oriented Lorentzian manifold `(M, g, τ)` is globally hyperbolic if it admits a Cauchy
hypersurface. -/
def IsGloballyHyperbolic (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (τ : VectorField d M) : Prop :=
  ∃ S : Set M, IsCauchyHypersurface d M g τ S

/-- A tangent vector `w ∈ T_p M` represents the `g`-gradient of `f` at `p`. -/
def IsGradientAt (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (f : M → ℝ) (p : M) (w : TangentSpace (𝓡 d) p) : Prop :=
  ∀ v : TangentSpace (𝓡 d) p, g p w v = mfderiv (𝓡 d) 𝓘(ℝ) f p v

/-- An optical function on `U ⊆ M`: a smooth (`C^∞`) function whose `g`-gradient is everywhere
nonzero and null on `U`. -/
def IsOpticalFunction (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (U : Set M) (u : M → ℝ) : Prop :=
  ContMDiffOn (𝓡 d) 𝓘(ℝ) (⊤ : ℕ∞) u U ∧
    ∀ p ∈ U, ∃ w : TangentSpace (𝓡 d) p,
      IsGradientAt d M g u p w ∧ w ≠ 0 ∧ g p w w = 0

/-- A conjugate optical function to `u` on `U ⊆ M`: an optical function `v` on `U` satisfying
`g(∇v, ∇u) < 0` everywhere on `U`. -/
def IsConjugateOpticalFunction (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : TensorField02 d M) (U : Set M) (u v : M → ℝ) : Prop :=
  IsOpticalFunction d M g U v ∧
    ∀ p ∈ U, ∀ wu wv : TangentSpace (𝓡 d) p,
      IsGradientAt d M g u p wu → IsGradientAt d M g v p wv → g p wv wu < 0

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
      [IsManifold (𝓡 (n + 1)) (⊤ : ℕ∞) M]
      (g : TensorField02 (n + 1) M) (τ : VectorField (n + 1) M),
      IsLorentzianMetric n M g →
      IsTimeOrientation (n + 1) M g τ →
      IsGloballyHyperbolic (n + 1) M g τ →
      ∀ (U : Set M), IsOpen U → U.Nonempty →
      ∀ (u : M → ℝ), IsOpticalFunction (n + 1) M g U u →
      ∃ (v : M → ℝ), IsConjugateOpticalFunction (n + 1) M g U u v := by
  sorry

end OMA.S_mo_456561
