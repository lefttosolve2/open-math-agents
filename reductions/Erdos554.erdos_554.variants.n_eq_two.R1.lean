import FormalConjectures.ErdosProblems.«554»

/-! Reduction of Erdős Problem 554 in the first open case `n = 2`.  H1 is the numerator upper
envelope for the pentagon Ramsey number supplied by the recent improved odd-cycle bound.  H2 is
the hard multicolour-triangle growth core: that envelope is negligible compared with the triangle
Ramsey number.  H3 is the nonnegative ratio-comparison squeeze. -/

namespace OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1

open Filter SimpleGraph
open scoped Topology

/-- Numerator upper core: the pentagon multicolour Ramsey number is eventually bounded by the
`n = 2` case of the improved odd-cycle envelope. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    (multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) + 1

/-- Denominator growth core: the improved pentagon upper envelope is asymptotically negligible
relative to the multicolour triangle Ramsey number. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ ↦
    ((6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) + 1) /
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

/-- Comparison squeeze: a nonnegative numerator below an asymptotically negligible upper envelope
has ratio tending to zero. -/
def H3 : Prop :=
  (∀ᶠ k : ℕ in atTop,
    (multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) + 1) →
  Tendsto (fun k : ℕ ↦
    ((6 : ℝ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) + 1) /
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0) →
  Tendsto (fun k : ℕ ↦ (multicolourGraphRamsey k (cycleGraph 5) : ℝ) /
    (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @Erdos554.erdos_554.variants.n_eq_two := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1
