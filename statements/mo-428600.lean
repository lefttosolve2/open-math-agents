import Mathlib

/-!
# MathOverflow 428600: A property of almost Riemannian submersions

Source: https://mathoverflow.net/questions/428600
Title: A property of almost Riemannian submersions

Definition: A smooth map `f : M → N` of smooth Riemannian manifolds is an `ε`-almost Riemannian
submersion (for `0 ≤ ε < 1/100`) if for every `x : M` and every tangent vector `ξ : T_x M`
orthogonal to the fiber `f⁻¹(f(x))`, one has
`(1 - ε) ‖df(ξ)‖ ≤ ‖ξ‖ ≤ (1 + ε) ‖df(ξ)‖`.

Question: Given a smooth proper `ε`-almost Riemannian submersion `f : M → N`, does there exist
`δ > 0` (depending on `ε`, the geometry of `N`, and a lower bound on the sectional curvature of
`M`, independent of other geometric properties of `M`) such that for every `y : N` and every
shortest path `γ : [a, b] → M` with endpoints in `f⁻¹(y)` whose initial velocity `γ'(a)` is
`ε`-almost orthogonal to the fiber (`|α - π/2| < ε`), the image `f(γ)` is not contained in the
`δ`-neighborhood of `y`?

We state this uniform existence question for compact connected flat smooth Riemannian manifolds
(whose sectional curvature is identically `0`) and smooth proper `ε`-almost Riemannian submersions
with connected positive-dimensional fibers, for `0 < ε < 1/100`.
-/

open Bundle Manifold
open scoped ContDiff ENNReal

namespace OMA.S_mo_428600

/-- A smooth Riemannian manifold `M` modeled on `E` is flat of dimension `d` (locally isometric to
Euclidean space `ℝ^d`, so its sectional curvature is identically `0`) if every point has an open
neighborhood admitting a smooth open embedding into `EuclideanSpace ℝ (Fin d)` with smooth inverse
whose manifold differential is a linear isometry at every point of the neighborhood. -/
def IsFlatRiemannian (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)] (d : ℕ) : Prop :=
  ∀ x : M, ∃ (U : Set M) (φ : M → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → M),
    IsOpen U ∧ x ∈ U ∧ IsOpen (φ '' U) ∧
    (∀ y ∈ U, ψ (φ y) = y) ∧
    (∀ z ∈ φ '' U, φ (ψ z) = z) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ φ U ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ (φ '' U) ∧
    ∀ y ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) y,
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ y w) = inner ℝ v w

/-- A smooth proper `ε`-almost Riemannian submersion `f : M → N` between smooth Riemannian
manifolds: `f` is `C^∞`, proper, has surjective differential at every point, and satisfies
`(1 - ε) ‖df_x(ξ)‖ ≤ ‖ξ‖ ≤ (1 + ε) ‖df_x(ξ)‖` for every `x : M` and every horizontal vector
`ξ : T_x M` (orthogonal to the fiber tangent space `ker (df_x)`). -/
def IsEpsAlmostRiemannianProperSubmersion
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    [EMetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [RiemannianBundle (fun (y : N) ↦ TangentSpace 𝓘(ℝ, F) y)]
    (ε : ℝ) (f : M → N) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧
  IsProperMap f ∧
  (∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) ∧
  ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x),
    (∀ v : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = 0 → inner ℝ ξ v = 0) →
    (1 - ε) * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x ξ‖ ≤ ‖ξ‖ ∧
    ‖ξ‖ ≤ (1 + ε) * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x ξ‖

/-- A nonzero tangent vector `u : T_x M` is `ε`-almost orthogonal to the fiber tangent space
`ker (df_x)` if every nonzero `v ∈ ker (df_x)` forms an angle `α` with `u` satisfying
`|α - π / 2| < ε`. -/
def IsEpsAlmostOrthogonalToFiber
    (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    [EMetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [RiemannianBundle (fun (y : N) ↦ TangentSpace 𝓘(ℝ, F) y)]
    (ε : ℝ) (f : M → N) (x : M) (u : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  u ≠ 0 ∧ ∀ v : TangentSpace 𝓘(ℝ, E) x,
    v ≠ 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v = 0 →
    |InnerProductGeometry.angle u v - Real.pi / 2| < ε

theorem main :
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 100 →
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (N : Type) [EMetricSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
      [RiemannianBundle (fun (y : N) ↦ TangentSpace 𝓘(ℝ, F) y)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun (y : N) ↦ TangentSpace 𝓘(ℝ, F) y)]
      [IsRiemannianManifold 𝓘(ℝ, F) N]
      [CompactSpace N] [ConnectedSpace N]
      (dN : ℕ), 0 < dN → IsFlatRiemannian F N dN →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      [CompactSpace M] [ConnectedSpace M]
      (dM : ℕ), dN < dM → IsFlatRiemannian E M dM →
    ∀ (f : M → N),
      IsEpsAlmostRiemannianProperSubmersion E F ε f →
      (∀ y : N, ConnectedSpace (f ⁻¹' {y})) →
      ∀ (y : N) (a b : ℝ) (γ : ℝ → M),
        a < b →
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ →
        (∀ t ∈ Set.Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1‖ = 1) →
        Manifold.pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b) →
        γ a ≠ γ b →
        f (γ a) = y → f (γ b) = y →
        IsEpsAlmostOrthogonalToFiber E F ε f (γ a) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ a 1) →
        ¬ (∀ t ∈ Set.Icc a b, edist (f (γ t)) y < ENNReal.ofReal δ) := by
  sorry

end OMA.S_mo_428600
