import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

/-!
# A generator test for almost sure convergence
Source: https://mathoverflow.net/questions/450169
Related proposal: https://github.com/lefttosolve2/open-math-agents/pull/162871.

Use a nonnegative time-dependent Lyapunov function V in the stopped
Dynkin domain. G denotes (∂ₜ + Aₜ)V. The standard stopped Dynkin identity
is the stochastic input below, required only at bounded first passages.
Assume G ≤ 0 and V(t,x) ≥ w(t)|x-a|² with w tending to infinity.
We prove a uniform-in-time maximal inequality, then convergence on a
single full-measure set. Pointwise decay of the variance would not suffice.

For the motivating modified OU equation use V(t,x) = exp(t)x² + exp(-t).
The time derivative is exp(t)x² - exp(-t), while AₜV is
-2 exp(t)x² + exp(-t). Thus G = -exp(t)x² and w(t) = exp(t).
Only nonnegative times are used. Paths may be extended constantly to
negative times. A continuous realization of V along X is used.
-/

open Filter MeasureTheory Set

namespace OMA.S_mo_450169

noncomputable def hit (v : ℝ → ℝ) (N : ℕ) (r : ℝ) : ℝ := by
  classical
  exact if (Icc 0 (N : ℝ) ∩ {t | r ≤ v t}).Nonempty then
    sInf (Icc 0 (N : ℝ) ∩ {t | r ≤ v t}) else N

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ → Ω → ℝ) (V G : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (a : ℝ),
    Tendsto w atTop atTop → (∀ t x, 0 ≤ V t x) →
    (∀ t x, 0 ≤ t → w t * (x-a)^2 ≤ V t x) →
    (∀ t x, 0 ≤ t → G t x ≤ 0) →
    let Y := fun ω t => V t (X t ω)
    (∀ ω, Continuous (Y ω)) → Integrable (fun ω => Y ω 0) P →
    (∀ (N : ℕ) (r : ℝ), 0 < r →
      let τ := fun ω => hit (Y ω) N r
      Integrable (fun ω => Y ω (τ ω)) P ∧
      (∫ ω, Y ω (τ ω) ∂P) = (∫ ω, Y ω 0 ∂P) +
        ∫ ω, (∫ s in Ioc 0 (τ ω), G s (X s ω)) ∂P) →
    (∀ r : ℝ, 0 < r →
      P.real {ω | ∃ t : ℝ, 0 ≤ t ∧ r ≤ Y ω t} ≤ (∫ ω, Y ω 0 ∂P) / r) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (nhds a) := by
  sorry

end OMA.S_mo_450169
