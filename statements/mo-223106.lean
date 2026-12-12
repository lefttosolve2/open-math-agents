import Mathlib

/-!
# A counterexample for bounded stopping times matching finitely many call payoffs

Source: https://mathoverflow.net/questions/223106

The question asks whether a Brownian embedding can always be approximated
in probability by bounded stopping times that match a prescribed finite
set of call payoffs exactly. This statement gives a counterexample.
Starting from a standard Brownian motion, one obtains a standard Brownian
motion on the product probability space and an almost surely finite
stopping time in its natural filtration. The stopped process is uniformly
integrable, and its terminal value is centered and is almost surely in
`{-1, 1}`. No essentially bounded random time with integrable payoffs
can match its three call payoffs at strikes `-1`, `0`, and `1`.
In particular, enlarging the filtration or adding the approximation
condition cannot produce the bounded stopping time requested.
The first-exit construction is based on Michael's answer on MathOverflow.
-/

namespace OMA.S_mo_223106

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- A centered two-point Brownian embedding whose three call payoffs
cannot be matched by any essentially bounded random time. -/
theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → (∀ t, Measurable (B t)) →
      ∃ X : ℝ≥0 → Ω × Ω → ℝ,
        IsBrownianReal X (P.prod P) ∧
        ∃ hm : ∀ t, StronglyMeasurable (X t),
        ∃ τ : Ω × Ω → ℝ≥0∞,
          IsStoppingTime (Filtration.natural X hm) τ ∧
          (∀ᵐ w ∂P.prod P, τ w ≠ ⊤) ∧
          UniformIntegrable (fun t : ℝ≥0 => fun w => X (min (τ w) ↑t).toNNReal w)
            1 (P.prod P) ∧
          let Y : Ω × Ω → ℝ := fun w => X (τ w).toNNReal w
          Measurable Y ∧
          (∀ᵐ w ∂P.prod P, |Y w| = 1) ∧
          (∫ w, Y w ∂P.prod P) = 0 ∧
          ∀ σ : Ω × Ω → ℝ≥0, (∃ T, ∀ᵐ w ∂P.prod P, σ w ≤ T) →
            ¬ (∀ k ∈ ({-1, 0, 1} : Finset ℝ),
              Integrable (fun w => max (X (σ w) w - k) 0) (P.prod P) ∧
              ∫ w, max (X (σ w) w - k) 0 ∂P.prod P =
                ∫ w, max (Y w - k) 0 ∂P.prod P) := by
  sorry

end OMA.S_mo_223106
