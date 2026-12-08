import Mathlib

/-!
# A closed event F does not make the ODE reconstruction a valid comparison for an SDE
Source: https://mathoverflow.net/questions/128276

The asker considers `dX = sigma(X) dW + lambda(X) dt`, an event `E` of paths, the naive
reconstruction `Wf(t) = int_0^t sigma(f)^{-1} (f' - lambda) ds` defined on `C^1` paths, and asks
for a sufficient condition on `F` guaranteeing `P[X in E] <= P[W in F]` whenever
`Wf in F` for every `f in E ∩ C^1`; he guesses that closedness of `F` (uniform topology) suffices.

Claim formalized (the guess is false, already for the simplest SDE `dX = dW`, that is
`sigma = 1`, `lambda = 0`, `d = 1`, where `X = W` is a Brownian motion and `Wf(t) = int_0^t f'`):
for every Brownian motion `B` (Mathlib `IsBrownianReal`) there are a Borel event `E` of
continuous paths and a closed set `F` (compact-open topology, i.e. uniform convergence on compacts)
such that `Wf in F` for every `C^1` path `f in E`, and yet `P[B in F] < P[B in E]`.
The reason is that Brownian paths are almost surely not `C^1`, so the hypothesis on `F` only
constrains a null set of paths.
-/

universe u

namespace OMA.S_mo_128276

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A continuous path on `[0, infinity)` is `C^1` (one-sided at `0`). -/
def IsC1Path (f : C(ℝ≥0, ℝ)) : Prop :=
  ContDiffOn ℝ 1 (fun x : ℝ => f x.toNNReal) (Set.Ici 0)

theorem main : ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∃ E F : Set C(ℝ≥0, ℝ), MeasurableSet[borel C(ℝ≥0, ℝ)] E ∧ IsClosed F ∧
      (∀ f ∈ E, IsC1Path f → ∃ w ∈ F, ∀ t : ℝ≥0,
        w t = ∫ s in (0 : ℝ)..(t : ℝ), derivWithin (fun x : ℝ => f x.toNNReal) (Set.Ici 0) s) ∧
      P {ω | ∃ f ∈ F, ∀ t, B t ω = f t} < P {ω | ∃ f ∈ E, ∀ t, B t ω = f t} := by
  sorry

end OMA.S_mo_128276
