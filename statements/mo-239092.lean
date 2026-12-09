import Mathlib

/-!
# Fractional derivative of the Wright function

Source: https://mathoverflow.net/questions/239092
Credit: @SirMacke

The question: for `0 < α < 1`, is
  `u(t,x) = ∫_0^∞ t^{-α} φ(-α, 1-α; -y/t^α) f(x-y) dy`
(with `φ` the Wright function) a solution of the fractional drift equation
  `∂_t^α u(t,x) + ∂_x u(t,x) = 0`, `u(0,x) = f(x)`  (`x ∈ ℝ`, `t ≥ 0`),
where `∂_t^α` is the Caputo derivative
  `∂_t^α g(t) = 1/Γ(1-α) ∫_0^t g'(s) / (t-s)^α ds`?

Conventions (the source leaves them implicit):
* The source does not say which initial data `f` are allowed; we take the standard
  class of smooth compactly supported real functions.
* The formula for `u` only makes sense for `t > 0`; the initial condition `u(0,x) = f(x)`
  is read as `u(t,x) → f(x)` as `t → 0⁺`, and the Caputo derivative uses `g(s) = u(s,x)`
  on `(0,t)` (the first form of the definition given in the source).
* `1 / Γ` vanishes at the poles of `Γ`, as usual in the Wright series; Mathlib's
  `Real.Gamma` is `0` at nonpositive integers and `1/0 = 0`, matching this convention.
* "Is a solution" is stated as: `u` is differentiable in `t` and in `x` at every `t > 0`,
  the Caputo integrand is integrable on `(0,t)`, the equation holds for all `t > 0`, `x ∈ ℝ`,
  and the initial condition holds.
-/

namespace OMA.S_mo_239092

open MeasureTheory Filter Topology

/-- The Wright function `φ(β, γ; z) = ∑_{k ≥ 0} z^k / (k! Γ(β k + γ))`. -/
noncomputable def wright (β γ z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) * Real.Gamma (β * k + γ))

/-- The proposed solution `u(t,x) = ∫_0^∞ t^{-α} φ(-α, 1-α; -y/t^α) f(x-y) dy`. -/
noncomputable def u (α : ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), (1 / t ^ α) * wright (-α) (1 - α) (-(y / t ^ α)) * f (x - y)

/-- The Caputo derivative of order `α` at time `t` of `g`, starting from `0`:
`1/Γ(1-α) ∫_0^t g'(s) (t-s)^{-α} ds`. -/
noncomputable def caputo (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / Real.Gamma (1 - α) * ∫ s in (0 : ℝ)..t, deriv g s / (t - s) ^ α

theorem main : ∀ α : ℝ, 0 < α → α < 1 →
    ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      (∀ x : ℝ, Tendsto (fun t => u α f t x) (𝓝[>] 0) (𝓝 (f x))) ∧
      ∀ t : ℝ, 0 < t → ∀ x : ℝ,
        (∀ s ∈ Set.Ioc 0 t, DifferentiableAt ℝ (fun s => u α f s x) s) ∧
        DifferentiableAt ℝ (fun y => u α f t y) x ∧
        IntegrableOn (fun s => deriv (fun s => u α f s x) s / (t - s) ^ α) (Set.Ioo 0 t) ∧
        caputo α (fun s => u α f s x) t + deriv (fun y => u α f t y) x = 0 := by
  sorry

end OMA.S_mo_239092
