import Mathlib

/-!
# Integrability of the Caputo remainder kernel

Source: https://mathoverflow.net/questions/290928

Question (MathOverflow 290928). Let `x` be a differentiable function on `ℝ`, `t₀ < t` and
`α ∈ (0, 1)`. To prove the Caputo-derivative inequality `(1/2) D^α x^2 ≤ x D^α x` the asker
reduces it to integrability of `f(τ) = (x(t) - x(τ))^2 / (t - τ)^(α + 1)` on `(t₀, t)`.
Can it be proved that `f` is integrable?

`main` states that it is: `f` is Lebesgue integrable on `(t₀, t)`.
-/

namespace OMA.S_mo_290928

/-- For differentiable `x : ℝ → ℝ`, `t₀ < t` and `0 < α < 1`, the function
`τ ↦ (x t - x τ)^2 / (t - τ)^(α + 1)` is integrable on `(t₀, t)`. -/
theorem main :
    ∀ (x : ℝ → ℝ), Differentiable ℝ x → ∀ (t₀ t α : ℝ), t₀ < t → 0 < α → α < 1 →
      MeasureTheory.IntegrableOn (fun τ => (x t - x τ) ^ 2 / (t - τ) ^ (α + 1))
        (Set.Ioo t₀ t) := by
  sorry

end OMA.S_mo_290928
