import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A validation lower confidence bound for continuous–discrete mutual information

Source: https://mathoverflow.net/questions/321364
Credit: @siddsg7. Related ideas include Barber and Agakov (2003),
The IM Algorithm, and Hoeffding's inequality.

Given a uniform C on a known interval and any integer D, use a training
subsample to predict the equal-width bin of C given D. For example take
m bins, 0 < λ < 1, and let r(i|d) be (1-λ) times the empirical fraction
in bin i among training cases with D=d, plus λ/m. Use 1/m on unseen d.
Set s(c,d) = log(m r(bin(c)|d)). Then exp s has mean one under the
known C marginal for each d, and log λ ≤ s ≤ log m. There is no need
to know or truncate the distribution of D. Natural logarithms give nats.

Freeze this rule before looking at n independent validation pairs.
Report max(0, average validation score - ε). For failure probability δ
take ε = (b-a) sqrt(log(1/δ)/(2n)). The theorem proves the underlying
exponential tail bound directly against the FULL mutual information
defined by KL from the product of the marginals, even if infinite.
It applies conditional on any fixed training result and also allows a
continuous score in c. Poor prediction can give a vacuous lower bound.
-/
namespace OMA.S_mo_321364
open MeasureTheory InformationTheory ProbabilityTheory
noncomputable section
abbrev Pair := ℝ × ℕ
def MI (μ : Measure Pair) := klDiv μ (μ.fst.prod μ.snd)

def Claim : Prop :=
  ∀ (μ : Measure Pair) [IsProbabilityMeasure μ] (s : Pair → ℝ) (a b : ℝ),
    a < b → Measurable s → (∀ z, s z ∈ Set.Icc a b) →
    (∀ d, (∫ c, Real.exp (s (c,d)) ∂μ.fst) ≤ 1) →
    ENNReal.ofReal (∫ z, s z ∂μ) ≤ MI μ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ), 0 < n → ∀ (Z : Fin n → Ω → Pair),
      iIndepFun Z P → (∀ i, HasLaw (Z i) μ P) → ∀ ε : ℝ, 0 ≤ ε →
      P.real {ω | MI μ < ENNReal.ofReal ((∑ i, s (Z i ω)) / n - ε)} ≤
        Real.exp (-(n * ε)^2 / (2 * n * ((b-a)/2)^2))
end
theorem main : Claim := by
  sorry
end OMA.S_mo_321364
