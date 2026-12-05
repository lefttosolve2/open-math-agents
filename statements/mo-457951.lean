import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stein's identity for a continuous Gaussian process

MathOverflow question by tsnao. <https://mathoverflow.net/questions/457951>
The identity is the centered case of the Novikov–Furutsu formula, as identified
in the follow-up. See <https://arxiv.org/abs/1811.06579>.

A continuous centered Gaussian process on a compact nontrivial interval is
represented by its Borel Gaussian law on the space of continuous paths with
the supremum norm. The coordinate evaluation maps recover the process. Time
integration uses Lebesgue measure on the interval. Centering lets us write the
covariance kernel as the expectation of the product of two coordinates.
For the regularity of the functional, we take a continuously Fréchet differentiable
function whose derivative is represented by a jointly continuous, uniformly bounded
density against time measure. The density is the Volterra derivative in this setting.
The derivative bound gives at most linear growth in the path norm. Gaussian norm
moments and the bounded density give the integrability in the identity.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_457951

abbrev Time (T : ℝ) := Set.Icc (0 : ℝ) T

abbrev Path (T : ℝ) := C(Time T, ℝ)

noncomputable def timeMeasure (T : ℝ) : Measure (Time T) :=
  Measure.comap (Subtype.val : Time T → ℝ) volume

noncomputable def covarianceKernel {T : ℝ} [MeasurableSpace (Path T)]
    (μ : Measure (Path T)) (t s : Time T) : ℝ :=
  ∫ x, x t * x s ∂μ

theorem main :
    ∀ T : ℝ, 0 < T →
    letI : MeasurableSpace (Path T) := borel (Path T)
    ∀ μ : Measure (Path T), IsGaussian μ →
      (∀ t : Time T, (∫ x, x t ∂μ) = 0) →
      ∀ (g : Path T → ℝ) (density : Path T → Time T → ℝ),
        ContDiff ℝ 1 g → Continuous (Function.uncurry density) →
        (∃ B : ℝ, ∀ (x : Path T) (s : Time T), |density x s| ≤ B) →
        (∀ (x h : Path T),
          fderiv ℝ g x h = ∫ s, density x s * h s ∂timeMeasure T) →
        ∀ t : Time T,
          (∫ x, x t * g x ∂μ) =
            ∫ s, covarianceKernel μ t s * (∫ x, density x s ∂μ) ∂timeMeasure T := by
  sorry

end OMA.S_mo_457951
