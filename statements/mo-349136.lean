import Mathlib

/-!
# Best Dobrushin coefficient of a Markov kernel moving points at most `ε` except with probability `δ`
Source: https://mathoverflow.net/questions/349136

The asker considers the set `K_{ε,δ}` of Markov kernels `K` on a metric space `X` with
`K(· | x)(d(·, x) > ε) ≤ δ` for all `x`, and the Dobrushin coefficient
`D(K) = max_{x,x'} TV(K(· | x), K(· | x'))`.  Question 2.2 asks for a good upper bound on
`inf_{K ∈ K_{ε,δ}} D(K)`.

Claim formalized here: for every nontrivial normed space `E` (in particular `ℝⁿ` with any norm,
the asker's main focus), every `ε > 0` and every `δ ∈ [0,1)`, the infimum of `D(K)` over `K_{ε,δ}`
equals exactly `1 - δ` (independent of `ε` and of the dimension) and it is attained.
Here `TV(P,Q) = sup_A |P(A) - Q(A)|` over measurable `A`, and `D(K)` is the supremum of
`TV(K x, K x')` over all pairs of points.
-/

namespace OMA.S_mo_349136

open MeasureTheory ProbabilityTheory

/-- Total variation distance `sup_A |P(A) - Q(A)|` over measurable sets. -/
noncomputable def tv {X : Type*} [MeasurableSpace X] (P Q : Measure X) : ℝ :=
  ⨆ A : {A : Set X // MeasurableSet A}, |(P A.1).toReal - (Q A.1).toReal|

/-- Dobrushin coefficient of a kernel: the supremum over pairs of points of the total variation
distance between the two output distributions. -/
noncomputable def dobrushin {X : Type*} [MeasurableSpace X] (K : Kernel X X) : ℝ :=
  ⨆ p : X × X, tv (K p.1) (K p.2)

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (ε δ : ℝ), 0 < ε → 0 ≤ δ → δ < 1 →
    IsLeast {r : ℝ | ∃ K : Kernel E E, IsMarkovKernel K ∧
      (∀ x : E, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) ∧ r = dobrushin K} (1 - δ) := by
  sorry

end OMA.S_mo_349136
