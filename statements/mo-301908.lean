import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Tangent space at a finite atomic measure
Source: https://mathoverflow.net/questions/301908
We use the question's Hilbert velocity tangent (the closure of gradients).
Identifying tangent and cotangent vectors with the Riemannian metric, its
surjectivity is simultaneous interpolation of all covectors by the differential
of a compactly supported smooth function. The finite Kantorovich estimates give the local metric on each fixed-weight
stratum. A continuous increasing length bound for a labelled collision-free
path forces all its weights to be constant; one may take cumulative path length. The last identity is
the weighted-product gradient formula, expressed by dual pairing.
-/
namespace OMA.S_mo_301908
open Function Set
open scoped Manifold ContDiff

def Plan {n : ℕ} (a b : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = a i) ∧ (∀ j, ∑ i, P i j = b j)

noncomputable def cost {M : Type} [MetricSpace M] {n : ℕ}
    (x y : Fin n → M) (P : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * dist (x i) (y j)^2

def ProbabilityWeights {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∑ i, a i = 1

noncomputable def sqTransportCost {M : Type} [MetricSpace M] {n : ℕ}
    (x y : Fin n → M) (a b : Fin n → ℝ) : ℝ :=
  sInf (cost x y '' {P | Plan a b P})

/-- The velocity tangent at distinct positive-mass atoms is the closure of the
tuples of gradients of compactly supported smooth functions. In this finite
product all positive choices of weights give the same topology. -/
def velocityTangent {d n : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (g : Bundle.RiemannianMetric (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
    (p : Fin n → M) : Set ((i : Fin n) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (p i)) :=
  closure {v | ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ f ∧
    HasCompactSupport f ∧ ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) f (p i) =
      g.inner (p i) (v i)}

theorem main :
    (∀ (d n : ℕ) (M : Type) [MetricSpace M] [CompleteSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M] [SecondCountableTopology M]
      (p : Fin n → M), Injective p →
      ∀ ℓ : (i : Fin n) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (p i) →L[ℝ] ℝ,
        ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ f ∧
          HasCompactSupport f ∧ ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) f (p i) = ℓ i) ∧
    (∀ (M : Type) [MetricSpace M] (n : ℕ) (x y : Fin n → M)
      (a b : Fin n → ℝ), ProbabilityWeights a → ProbabilityWeights b →
      (∀ δ : ℝ, 0 < δ → (∀ i j, i ≠ j → δ ≤ dist (x i) (y j)) →
        ∀ P, Plan a b P → δ^2 * (∑ i, |a i - b i|) ≤ 2 * cost x y P) ∧
      ((∀ i j, dist (x i) (y i) ≤ dist (x i) (y j)) →
        ∃ P, Plan a a P ∧ cost x y P = ∑ i, a i * dist (x i) (y i)^2 ∧
          ∀ Q, Plan a a Q → cost x y P ≤ cost x y Q)) ∧
    (∀ (d n : ℕ) (M : Type) [MetricSpace M] [CompleteSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M] [SecondCountableTopology M]
      (g : Bundle.RiemannianMetric (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x))
      (p : Fin n → M), Injective p → velocityTangent g p = univ) ∧
    (∀ (M : Type) [MetricSpace M] (n : ℕ) (x : unitInterval → Fin n → M)
      (a : unitInterval → Fin n → ℝ) (c : unitInterval → ℝ),
      (∀ i, Continuous (fun t => x t i)) → (∀ t, Injective (x t)) →
      (∀ t, ProbabilityWeights (a t)) → Continuous c → Monotone c →
      (∀ s t, s ≤ t → sqTransportCost (x s) (x t) (a s) (a t) ≤ (c t-c s)^2) →
      ∀ s t, a s = a t) ∧
    (∀ (n d : ℕ) (a : Fin n → ℝ), ProbabilityWeights a →
      ∀ g ξ : Fin n → EuclideanSpace ℝ (Fin d),
        (∑ i, a i * inner ℝ ((a i)⁻¹ • g i) (ξ i)) = ∑ i, inner ℝ (g i) (ξ i)) := by
  sorry

end OMA.S_mo_301908
