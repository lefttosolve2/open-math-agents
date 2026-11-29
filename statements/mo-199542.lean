import Mathlib

/-!
# What does integrability of a strictly monotonic function imply about the tails of that function?

Source: https://mathoverflow.net/questions/199542

The question: if `f : ℝ₊ → [0,1]` is strictly decreasing and integrable, does
`f⁻¹(1/t) = o(t)` necessarily hold?

Here `ℝ₊` is the open half-line `(0, ∞)`, and the hypotheses on `f` are imposed there.
Since `f` is strictly decreasing it is injective, so `f⁻¹(1/t)` is the (at most one) point
`x > 0` with `f x = 1/t`; the value need not be attained for every `t`, as `f` need not be
continuous. The statement `f⁻¹(1/t) = o(t)` as `t → ∞` is therefore stated as: for every
`ε > 0` there is `T` such that for all `t ≥ T`, every `x > 0` with `f x = 1/t` satisfies
`x ≤ ε t`.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_199542

theorem main : ∀ f : ℝ → ℝ, StrictAntiOn f (Set.Ioi 0) → (∀ x > 0, f x ∈ Set.Icc (0 : ℝ) 1) →
    IntegrableOn f (Set.Ioi 0) →
    ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T, ∀ x > 0, f x = 1 / t → x ≤ ε * t := by
  sorry

end OMA.S_mo_199542
