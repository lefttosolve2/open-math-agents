import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Markovian structure in the concave majorant of Brownian motion

Source: https://arxiv.org/abs/2105.11042
Credit: @SirMacke

Source claim: "The process `2K - B` shares a number of other properties with `R_5`, and we conjecture
that it may have the distribution of `R_5`", where `B` is a standard one-dimensional Brownian
motion, `K` is its almost surely unique concave majorant on `[0, ∞)`, and `R_5` is a
5-dimensional Bessel process started at `0`.

Modelling:
* `B` is `IsBrownianReal` (Mathlib: Brownian finite-dimensional laws, a.s. continuous paths).
* `K t ω` is the least concave majorant of `s ↦ B s ω` on `[0, ∞)`, written as the infimum at `t`
  of all affine majorants `a + b s ≥ B s ω` for all `s ≥ 0` (the least concave majorant is the
  pointwise infimum of the affine functions above the function).
* `R_5` is the Euclidean norm of a 5-dimensional standard Brownian motion, i.e. of five independent
  `IsBrownianReal` processes (this is the definition of a 5-dim Bessel process from 0).
* "Has the distribution of `R_5`" is stated as equality of all finite-dimensional distributions
  (which determine the law of a process on the product space), together with a.e.-measurability of the
  finite-dimensional vector of `2K - B` (so that the pushforward is a genuine law).
-/

namespace OMA.S_arxiv_2105_11042

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Least concave majorant of `s ↦ f s` on `[0, ∞)` evaluated at `t`: the infimum of `a + b t` over
all affine functions `a + b s` dominating `f` on `[0, ∞)`. -/
noncomputable def concaveMajorant (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sInf {y : ℝ | ∃ a b : ℝ, (∀ s : ℝ≥0, f s ≤ a + b * s) ∧ y = a + b * t}

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (W : Fin 5 → ℝ≥0 → Ω' → ℝ), (∀ i, IsBrownianReal (W i) P') →
      iIndepFun (fun i ω' => (fun t => W i t ω')) P' →
    ∀ I : Finset ℝ≥0,
      AEMeasurable (fun ω (t : I) => 2 * concaveMajorant (fun s => B s ω) t - B t ω) P ∧
      P.map (fun ω (t : I) => 2 * concaveMajorant (fun s => B s ω) t - B t ω) =
        P'.map (fun ω' (t : I) => Real.sqrt (∑ i : Fin 5, (W i t ω') ^ 2)) := by
  sorry

end OMA.S_arxiv_2105_11042
