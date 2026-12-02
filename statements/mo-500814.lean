import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Is every line-preserving bijection between Hadamard manifolds a diffeomorphism?

Source: https://mathoverflow.net/questions/500814 (subrosar, September 25, 2025).
Credit: @John2305

The distance on each manifold is induced by its smooth Riemannian metric. Among complete
Riemannian manifolds, the global CAT(0) condition characterizes simply connected manifolds of
nonpositive sectional curvature. We use its Bruhat–Tits midpoint formulation. See Definition 1.1
and the Riemannian characterization in https://doi.org/10.1155/2009/906727.

On a Hadamard manifold the complete unit-speed geodesics are precisely the isometric embeddings
of the real line. Taking their ranges expresses the question about unparametrized lines.
-/

open Bundle Manifold
open scoped ContDiff

namespace OMA.S_mo_500814

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every pair admits a midpoint satisfying the Bruhat–Tits squared-distance inequality. -/
def HasNPCMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ m : X, 2 * dist x m = dist x y ∧ 2 * dist m y = dist x y ∧
    ∀ z : X, 4 * dist z m ^ 2 + dist x y ^ 2 ≤ 2 * dist z x ^ 2 + 2 * dist z y ^ 2

/-- The point set of a complete geodesic line, in its unit-speed parametrization. -/
def IsLine {X : Type*} [MetricSpace X] (s : Set X) : Prop :=
  ∃ γ : ℝ → X, Isometry γ ∧ s = Set.range γ

theorem main :
    ∀ (d e : ℕ) (_hd : 1 < d) (_he : 1 < e)
    (M N : Type*) [MetricSpace M] [MetricSpace N] [CompleteSpace M] [CompleteSpace N]
    [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (Model d) M] [ChartedSpace (Model e) N]
    [IsManifold 𝓘(ℝ, Model d) ∞ M] [IsManifold 𝓘(ℝ, Model e) ∞ N]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model d) x)]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, Model e) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model d) ∞ (Model d)
      (fun x : M => TangentSpace 𝓘(ℝ, Model d) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Model e) ∞ (Model e)
      (fun y : N => TangentSpace 𝓘(ℝ, Model e) y)]
    [IsRiemannianManifold 𝓘(ℝ, Model d) M] [IsRiemannianManifold 𝓘(ℝ, Model e) N]
    (_hM : HasNPCMidpoints M) (_hN : HasNPCMidpoints N) (f : M ≃ N)
    (_hf : ∀ s : Set M, IsLine s → IsLine (f '' s))
    (_hinv : ∀ s : Set N, IsLine s → IsLine (f.symm '' s)),
    ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, Model e) ∞ f ∧
      ContMDiff 𝓘(ℝ, Model e) 𝓘(ℝ, Model d) ∞ f.symm := by
  sorry

end OMA.S_mo_500814

