import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A Hilbert support criterion for Lᵖ-continuous characteristic functionals
Source: https://mathoverflow.net/questions/199039

Give the real test space E (e.g. Schwartz functions) the Lᵖ norm.
X ω is the random linear functional. We require only continuity at
zero of the real part of its characteristic functional. For *any*
sequence e of tests whose finite Gaussian sums have uniformly bounded
second moments in this norm, the coefficients X(eᵢ) are almost surely
square summable. There is no Gaussian or moment hypothesis on X.

Here is a concrete scale for the question. On the line, 1 ≤ p < 2,
choose s > 1/p - 1/2 and δ > 0. Write ⟨x⟩=(1+x²)^(1/2) and let hᵢ
be the orthonormal Hermite functions. Use
  eᵢ(x) = (1+i)^(-1/2-δ) ⟨x⟩^(-s) hᵢ(x).
Hölder gives ‖⟨·⟩^(-s) f‖ₚ ≤ ‖⟨·⟩^(-s)‖_{2p/(2-p)} ‖f‖₂.
Thus the required Gaussian bound follows from orthonormality and
unit coordinate variances, with constant the squared multiplier norm
times ∑ (1+i)^(-1-2δ). The conclusion places ⟨·⟩^(-s) X in the
negative Hermite space defined by squared coefficient weights
(1+i)^(-1-2δ). The proof formalizes the general support implication,
with the choice of test sequence and its norm bound as inputs.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace OMA.S_mo_199039

abbrev GaussSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def probe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) {n : ℕ} (v : GaussSpace n) := ∑ i : Fin n, v i • e i

theorem main : ∀ {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E →ₗ[ℝ] ℝ)
    (e : ℕ → E) (C : ℝ),
    (∀ f, Measurable (fun ω => X ω f)) →
    ContinuousAt (fun f => ∫ ω, Real.cos (X ω f) ∂P) 0 →
    (∀ n, Integrable (fun v : GaussSpace n => ‖probe e v‖^2) (stdGaussian (GaussSpace n))) →
    (∀ n, (∫ v : GaussSpace n, ‖probe e v‖^2 ∂stdGaussian (GaussSpace n)) ≤ C) →
    ∀ᵐ ω ∂P, Summable (fun i => (X ω (e i))^2) := by
  sorry

end OMA.S_mo_199039
