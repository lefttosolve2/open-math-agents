import Mathlib

/-!
# Band-restricted approximation in L^2 with the exponential weight
Source: https://mathoverflow.net/questions/111445

The asker takes a compactly supported C^1 function `f : ℝ → ℝ`, the measure
`dν(t) = e^{-t} dt` on `t > 0` (case (b)) and asks for
`δ(R) = min_g (∫ |f - ĝ|² dν)^{1/2}` over functions `g` supported in `[-R, R]`, where `ĝ(t) = ∫ g(s) e^{-i s t} ds`,
and in particular how fast `δ(R)` decreases as `R → ∞`.

Claim formalized: for every `R > 0` the infimum is `0`: for every `ε > 0` there is an integrable
`g` supported in `[-R, R]` with `∫_{t>0} |f(t) - ĝ(t)|² e^{-t} dt < ε²` (the integrand is integrable).
So `δ(R) = 0` for all `R > 0` (no decay rate in `R`; the infimum is not a positive quantity).
The reason is that `ĝ` is analytic in `t`'s dual variable, so the exponentials `e^{-ist}`, `|s| ≤ R`, span
a dense subspace of `L²((0,∞), e^{-t}dt)` (uniqueness of analytic continuation plus Fourier uniqueness).
-/

namespace OMA.S_mo_111445

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ R : ℝ, 0 < R →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : ℝ → ℂ, MeasureTheory.Integrable g ∧ (∀ s : ℝ, s ∉ Set.Icc (-R) R → g s = 0) ∧
      MeasureTheory.IntegrableOn
        (fun t : ℝ => ‖(f t : ℂ) - ∫ s, g s * Complex.exp (-(Complex.I * s * t))‖ ^ 2 * Real.exp (-t))
        (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ),
        ‖(f t : ℂ) - ∫ s, g s * Complex.exp (-(Complex.I * s * t))‖ ^ 2 * Real.exp (-t) < ε ^ 2 := by
  sorry

end OMA.S_mo_111445
