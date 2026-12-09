import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Can we "Curve" a manifold, as much as possible?

Source: https://mathoverflow.net/questions/281853 (Ali Taghavi, 23 Sep 2017)

Let `M` be a smooth (`C^∞`) `k`-dimensional manifold admitting a smooth embedding into some
Euclidean space `ℝ^m`. For any smooth embedding `g : M → ℝ^n`, the Gauss map
`φ_{M,n} : M → G(k, n)` sends `x ∈ M` to the `k`-dimensional tangent subspace
`T_x M = range (dg_x) ⊆ ℝ^n`.

Under the canonical smooth embedding of the real Grassmannian `G(k, n)` into `End(ℝ^n)` sending
each `k`-plane `V ⊆ ℝ^n` to its orthogonal projection `P_V : ℝ^n →L[ℝ] ℝ^n` (a self-adjoint
idempotent of rank `k`), `φ_{M,n} : M → G(k, n)` is a smooth immersion if and only if the
composite map `gaussMap k n g : M → (ℝ^n →L[ℝ] ℝ^n)` is smooth and has injective differential at
every point `x ∈ M`.

We formalize the title / primary question of MO 281853: for every smooth `k`-dimensional manifold
`M` that embeds smoothly into some `ℝ^m`, does there exist `n` and a smooth embedding `g : M → ℝ^n`
whose Gauss map `φ_{M,n} : M → G(k, n)` is a smooth immersion?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_281853

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A map `f : M → ℝ^n` from a `k`-dimensional smooth manifold is a smooth immersion if it is
`C^∞` and its differential `mfderiv` is injective at every point. -/
def IsSmoothImmersion (k n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    (f : M → Euc n) : Prop :=
  ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) ∞ f ∧
    ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) f x)

/-- A smooth embedding `f : M → ℝ^n` is a smooth immersion that is a topological embedding. -/
def IsSmoothEmbedding (k n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    (f : M → Euc n) : Prop :=
  IsSmoothImmersion k n f ∧ Topology.IsEmbedding f

/-- The Gauss map `M → G(k, n) ↪ End(ℝ^n)` sending `x ∈ M` to the orthogonal projection onto the
tangent space `range (mfderiv f x) ⊆ ℝ^n`. -/
noncomputable def gaussMap (k n : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (Euc k) M]
    (f : M → Euc n) (x : M) : Euc n →L[ℝ] Euc n :=
  (Submodule.span ℝ
    (Set.range (fun v : Euc k =>
      (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n) f x v : Euc n))) :
      Submodule ℝ (Euc n)).starProjection

theorem main :
    ∀ (k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc k) M]
      [IsManifold 𝓘(ℝ, Euc k) ∞ M],
      (∃ (m : ℕ) (f : M → Euc m), IsSmoothEmbedding k m f) →
      ∃ (n : ℕ) (g : M → Euc n), IsSmoothEmbedding k n g ∧
        ContMDiff 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n →L[ℝ] Euc n) ∞ (gaussMap k n g) ∧
        ∀ x : M, Function.Injective
          (mfderiv 𝓘(ℝ, Euc k) 𝓘(ℝ, Euc n →L[ℝ] Euc n) (gaussMap k n g) x) := by
  sorry

end OMA.S_mo_281853
