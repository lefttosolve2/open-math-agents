import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Is the bracket filtration dependent?
Source: https://mathoverflow.net/questions/252872

Use the realized quadratic variation characterization, Theorem 6.14 in
https://www.maths.ox.ac.uk/system/files/attachments/b8.2-NewNotesAME.pdf .
For a continuous local martingale in either filtration, the continuous
compensator of its square starting at zero is the probability limit at
each t of sums of squared increments over partitions of [0,t] of vanishing
mesh. This standard theorem is the stochastic input, expressed below for
the uniform partitions. It is applied separately in each filtration.

We allow different versions of the martingale in the two filtrations,
agreeing only almost surely at each deterministic time. We obtain a
single full-measure set for all real times, and hence agreement even at
random times chosen without any adaptedness requirement.
-/

open Filter MeasureTheory
open scoped NNReal

namespace OMA.S_mo_252872

noncomputable def realized {Ω : Type} (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n+1),
    (X (t * ((j : ℝ≥0) + 1) / (n+1)) ω - X (t * (j : ℝ≥0) / (n+1)) ω)^2

def IsBracket {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X A : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, Continuous (fun t => A t ω)) ∧
  ∀ t, TendstoInMeasure P (realized X t) atTop (A t)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y A B : ℝ≥0 → Ω → ℝ),
    (∀ t, X t =ᵐ[P] Y t) → IsBracket P X A → IsBracket P Y B →
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω := by
  sorry

end OMA.S_mo_252872
