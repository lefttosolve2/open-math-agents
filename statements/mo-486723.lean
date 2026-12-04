import Mathlib

/-!
# On extension of mean curvature flow from the surface to the whole inside body

Source: https://mathoverflow.net/questions/486723
Credit: @bufoproover

Let Ω be the interior of a smooth convex body in ℝⁿ, with closure K₀.
Consider the smooth mean curvature flow X of its boundary on [0, T), with
X(0, x) = x and ∂ₜX(t, x) = −Hν at X(t, x) for 0 < t < T and x ∈ ∂Ω.
Here ν is the outward unit normal and H is the sum, not the average, of
the principal curvatures. Each time slice parametrizes the boundary Σₜ
of the enclosed convex body Kₜ by a smooth embedding. At the finite
extinction time T the boundaries converge in Hausdorff distance to a
singleton, and the supremum of the norm of the second fundamental form
tends to infinity as t approaches T from below.

The conjectured answer in the source is affirmative: there is a single
time-independent vector field η, smooth on all of K₀, and a smooth flow
map F on [0, T) × K₀ with values in K₀. Read the initial condition in the
extension display as F(0, x) = x. For 0 < t < T and x ∈ Ω, the time
derivative of F(t, x) is η(F(t, x)). For every 0 ≤ t < T the restriction of
η to Σₜ is −Hν.

The ambient coordinates are indexed by Fin n. A smooth convex body is
compact and convex with nonempty interior and is represented by a smooth
defining function ρ whose nonpositive sublevel set is the body and whose
gradient is nonzero on the boundary. The outward normal is the normalized
gradient. The second fundamental form is computed by differentiating
that normal in tangent directions and extending the form by zero in the
normal direction. Its trace gives H and its Frobenius norm measures
curvature blow-up. Smoothness of maps on their stated domains is expressed
using ContDiffOn.
-/

namespace OMA.S_mo_486723

open Set Filter
open scoped ContDiff Matrix.Norms.Frobenius

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsSmoothConvexBody {n : ℕ} (K : Set (Ambient n))
    (ρ : Ambient n → ℝ) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ContDiff ℝ ∞ ρ ∧ K = {p | ρ p ≤ 0} ∧
    (∀ p ∈ frontier K, gradient ρ p ≠ 0)

noncomputable def outwardNormal {n : ℕ} (ρ : Ambient n → ℝ)
    (p : Ambient n) : Ambient n :=
  ‖gradient ρ p‖⁻¹ • gradient ρ p

noncomputable def secondFundamentalForm {n : ℕ} (ρ : Ambient n → ℝ)
    (p : Ambient n) : Matrix (Fin n) (Fin n) ℝ :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let ν := outwardNormal ρ p
  Matrix.of fun i j =>
    inner ℝ (fderiv ℝ (outwardNormal ρ) p (e i - (inner ℝ ν (e i)) • ν)) (e j)

noncomputable def curvatureVelocity {n : ℕ} (ρ : Ambient n → ℝ)
    (p : Ambient n) : Ambient n :=
  (-(Matrix.trace (secondFundamentalForm ρ p))) • outwardNormal ρ p

def IsExtinguishingConvexMCF {n : ℕ} (T : ℝ) (K : ℝ → Set (Ambient n))
    (ρ : ℝ → Ambient n → ℝ) (X : ℝ → Ambient n → Ambient n) : Prop :=
  0 < T ∧
    (∀ t ∈ Ico 0 T, IsSmoothConvexBody (K t) (ρ t)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry X) (Ico 0 T ×ˢ frontier (K 0)) ∧
    (∀ x ∈ frontier (K 0), X 0 x = x) ∧
    (∀ t ∈ Ico 0 T,
      X t '' frontier (K 0) = frontier (K t) ∧
        ∃ Y : Ambient n → Ambient n,
          ContDiffOn ℝ ∞ Y (frontier (K t)) ∧ LeftInvOn Y (X t) (frontier (K 0))) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier (K 0),
      HasDerivAt (fun s => X s x) (curvatureVelocity (ρ t) (X t x)) t) ∧
    (∃ p : Ambient n,
      Tendsto (fun t => Metric.hausdorffDist (frontier (K t)) {p})
        (nhdsWithin T (Ico 0 T)) (nhds 0)) ∧
    (∀ M : ℝ, ∀ᶠ t in nhdsWithin T (Ico 0 T),
      ∃ y ∈ frontier (K t), M < ‖secondFundamentalForm (ρ t) y‖)

theorem main :
    ∀ (n : ℕ) (T : ℝ) (K : ℝ → Set (Ambient n))
      (ρ : ℝ → Ambient n → ℝ) (X : ℝ → Ambient n → Ambient n),
      IsExtinguishingConvexMCF T K ρ X →
      ∃ (η : Ambient n → Ambient n) (F : ℝ → Ambient n → Ambient n),
        ContDiffOn ℝ ∞ η (K 0) ∧
        ContDiffOn ℝ ∞ (Function.uncurry F) (Ico 0 T ×ˢ K 0) ∧
        (∀ t ∈ Ico 0 T, MapsTo (F t) (K 0) (K 0)) ∧
        (∀ x ∈ K 0, F 0 x = x) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ interior (K 0),
          HasDerivAt (fun s => F s x) (η (F t x)) t) ∧
        (∀ t ∈ Ico 0 T, ∀ y ∈ frontier (K t),
          y ∈ K 0 ∧ η y = curvatureVelocity (ρ t) y) := by
  sorry

end OMA.S_mo_486723
