import Mathlib

/-!
# Large correlation with small mutual information
Source: https://mathoverflow.net/questions/236505
For a Gaussian pair the mutual information is an increasing function of the correlation coefficient.
The asker wants a joint distribution of two continuous random variables where a large correlation
coexists with a small mutual information. Claim: for every `ε > 0` there is an absolutely
continuous probability measure `P` on `ℝ × ℝ` with finite second moments, whose correlation
coefficient exceeds `1 - ε` while the mutual information
`I(X,Y) = KL(P ‖ P_X ⊗ P_Y)` (in nats) is below `ε`.
-/

namespace OMA.S_mo_236505

open MeasureTheory ProbabilityTheory InformationTheory

theorem main : ∀ ε : ℝ, 0 < ε → ∃ P : Measure (ℝ × ℝ), IsProbabilityMeasure P ∧
    P ≪ volume ∧ MemLp Prod.fst 2 P ∧ MemLp Prod.snd 2 P ∧
    1 - ε < cov[Prod.fst, Prod.snd; P] / Real.sqrt (Var[Prod.fst; P] * Var[Prod.snd; P]) ∧
    (klDiv P ((P.map Prod.fst).prod (P.map Prod.snd))).toReal < ε := by
  sorry

end OMA.S_mo_236505
