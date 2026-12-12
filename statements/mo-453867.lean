import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

/-!
# Small positive Dirichlet Helmholtz parameter and the pole profile
Source: https://mathoverflow.net/questions/453867
For the free fundamental solution compare https://arxiv.org/abs/1402.3003,
Section 2, with opposite operator sign.

Write r=|y-x|, κ=√λ, ν=(N-2)/2. Take P equal to a compact interior
cutoff (one near x) times the real part of
  -(i/4) (κ/(2πr))^ν H_ν^(1)(κr).
In dimension two this is Y₀(κr)/4. The standard free-space identity
and product rule give (Δ+λ)P=δ_x+f with f smooth supported off x
in the cutoff annulus. By the small-argument Bessel expansion take
 b(y)=log r,           c=1/(2π)                    if N=2,
 b(y)=r^(2-N),         c=-1/((N-2)|S^(N-1)|)       if N>2.
Then P/b→c. Keeping the full free solution is important: just
subtracting the leading Laplace singularity need not leave a bounded
error in higher dimensions.

The second input K is the ordinary Dirichlet inverse of -Δ on
V=C₀(Ω), bounded by comparison with the torsion function of a containing
ball. E consists of locally integrable functions continuous away from x
and vanishing at the boundary, D is distributions, I and J are inclusions
from V, A is Δ+λ on E, L the punctured neighborhood filter, val evaluation
away from the pole. We construct the correction by contraction for
λ‖K‖<1 (k below denotes λ), prove the exact Green equation, a finite limit after subtracting
the full parametrix and the leading ratio. Interior regularity further
makes the correction smooth near x.
-/

open Filter Topology
namespace OMA.S_mo_453867

theorem main : ∀ {V E D X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
    (K : V →L[ℝ] V) (I : V →ₗ[ℝ] E) (J : V →ₗ[ℝ] D)
    (A : E →ₗ[ℝ] D) (val : E →ₗ[ℝ] X → ℝ)
    (P : E) (δ : D) (f : V) (k c : ℝ) (L : Filter X) (b : X → ℝ),
    0 < k → k*‖K‖ < 1 → A P = δ + J f →
    (∀ v, A (I (K v)) = k • J (K v) - J v) →
    (∀ v, ∃ d : ℝ, Tendsto (val (I v)) L (𝓝 d)) →
    Tendsto (fun y => (b y)⁻¹) L (𝓝 0) →
    Tendsto (fun y => val P y / b y) L (𝓝 c) →
    ∃ G : E, A G = δ ∧ (∃ d : ℝ, Tendsto (fun y => val G y - val P y) L (𝓝 d)) ∧
      Tendsto (fun y => val G y / b y) L (𝓝 c) := by
  sorry

end OMA.S_mo_453867
