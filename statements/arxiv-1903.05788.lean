import Mathlib

/-!
# An event bound under an absolutely continuous change of law

Bruce Hajek and Michael Livesay, *On non-unique solutions in mean field games*,
Appendix A, Lemma 2.
https://arxiv.org/abs/1903.05788

For two probability measures with the second absolutely continuous with
respect to the first, a bound on the Lp norm of the Radon–Nikodym derivative
controls the probability of every measurable event. The exponent on the
original probability is the reciprocal of the Hölder conjugate of p.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_arxiv_1903_05788

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P P' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (h : P' ≪ P)
    {p q : ℝ} (hpq : p.HolderConjugate q) {c : ℝ≥0}
    (hc : (∫⁻ ω, (P'.rnDeriv P ω) ^ p ∂P) ^ (1 / p) ≤ (c : ℝ≥0∞))
    (A : Set Ω) (hA : MeasurableSet A),
    P' A ≤ (c : ℝ≥0∞) * (P A) ^ (1 / q) := by
  sorry

end OMA.S_arxiv_1903_05788
