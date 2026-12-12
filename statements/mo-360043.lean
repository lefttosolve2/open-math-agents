import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rapid convergence of localized Fourier transforms in good cones
Source: https://mathoverflow.net/questions/360043
For the seminorm formulation see https://mathoverflow.net/a/360227.
We give a propagation argument to obtain the uniform decay needed there.

Fix a cutoff and closed frequency cone missing the wave front over its
support. Write y = sω tending to zero in a proper subcone. Choose δ > 0
so that ω + B(0,3δ) stays uniformly inside the tube cone. In high
frequencies ξ use one of the following unit-speed-parameter conventions.
* If ω·ξ ≥ δ|ξ|, run from zero to y along ω.
* Otherwise run from y + η to y along −η where η = ω − 2δ ξ/|ξ|.
  Here −η·ξ ≥ δ|ξ|. The starting points stay in a compact interior set
  and all segments stay in a fixed proper subcone by convexity.

Let d be the direction used. Fⱼ is the localized Fourier transform
along that segment, with the cutoff differentiated j times in direction d.
The Cauchy–Riemann equations and integration by parts give
  Fⱼ' = −(d·ξ) Fⱼ − i Fⱼ₊₁.
At zero use the right derivative given by distributional convergence
of the same cutoff pairings. For uⱼ = |Fⱼ|², w = max(1,δ|ξ|), the
differential inequality below follows by 2ab ≤ a² + b². For bounded
low frequencies use length zero and the actual interior values.

The remaining analytic inputs are uniform polynomial bounds of a
fixed order m (bounded distributions on the fixed compact support),
rapid decay at the start (wave front definition or interior smoothness)
and of the boundary squares b, and convergence on bounded frequencies
by compactness of the family of modulated tests. Directional derivatives
at each order are bounded combinations of finitely many fixed cutoffs.
e is the squared Fourier error. We derive all weighted uniform limits
by a scalar barrier induction, without assuming uniform rapid decay
at interior points approaching the boundary. Since w is comparable
to 1+|ξ|, these are precisely the extra Hörmander convergence tests
after squaring. The weak convergence is given in the question.
-/

open Filter Set
namespace OMA.S_mo_360043

theorem main : ∀ {Y I : Type} (l : Filter Y) (w : I → ℝ)
    (L e : Y → I → ℝ) (b : I → ℝ) (u du : ℕ → Y → I → ℝ → ℝ) (m : ℕ),
    (∀ i, 1 ≤ w i) → (∀ y i, 0 ≤ L y i) →
    (∀ j y i, ContinuousOn (u j y i) (Icc 0 (L y i))) →
    (∀ j y i t, t ∈ Ico 0 (L y i) →
      HasDerivWithinAt (u j y i) (du j y i t) (Ici t) t ∧
      du j y i t ≤ u (j+1) y i t - w i * u j y i t) →
    (∀ j, ∃ C > (0:ℝ), ∀ y i t, t ∈ Icc 0 (L y i) →
      u j y i t ≤ C * w i ^ m) →
    (∀ j k : ℕ, ∃ A > (0:ℝ), ∀ y i, u j y i 0 * w i ^ k ≤ A) →
    (∀ k : ℕ, ∃ B > (0:ℝ), ∀ i, b i * w i ^ k ≤ B) →
    (∀ y i, e y i ≤ 2 * (u 0 y i (L y i) + b i)) →
    (∀ N : ℕ, ∀ R : ℝ, ∀ ε > (0:ℝ), ∀ᶠ y in l, ∀ i, w i ≤ R → e y i * w i ^ N < ε) →
    ∀ N : ℕ, ∀ ε > (0:ℝ), ∀ᶠ y in l, ∀ i, e y i * w i ^ N < ε := by
  sorry

end OMA.S_mo_360043
