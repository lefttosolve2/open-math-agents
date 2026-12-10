import Mathlib

/-!
# Fuchsian equation with four finite singularities and the Heun equation
Source: https://mathoverflow.net/questions/445490

The asker writes the Fuchsian equation with four finite regular singular points
`α, β, γ, δ` and local exponents `(a₁,a₂), (b₁,b₂), (c₁,c₂), (d₁,d₂)` summing to `2`,
applies the Mobius map `t = (z-α)(β-δ) / ((β-α)(z-δ))` (sending `α, β, δ` to `0, 1, ∞`) and the
prefactor `((z-α)/(z-δ))^a₁ ((z-β)/(z-δ))^b₁ ((z-γ)/(z-δ))^c₁`, and obtains the Heun equation
with parameters `a = t(γ)`, `α_H = a₁+b₁+c₁+d₁`, `β_H = a₁+b₁+c₁+d₂`, `γ_H = 1+a₁-a₂`,
`δ_H = 1+b₁-b₂` (so `ε_H = 1+c₁-c₂`) and a long accessory parameter `q`.
He asks whether the substitution and the long expression for `q` are right.

Claim (real variable, region `z > δ > γ > β > α`, where all the powers are real powers of positive
numbers): for every `C²` function `y`, the Fuchsian operator applied to
`w(z) = prefactor(z) * y(t(z))` equals `prefactor(z) * t'(z)^2` times the Heun operator (with the
asker's `q`) applied to `y` at `t(z)`.  Hence `w` solves the Fuchsian equation iff `y` solves
the Heun equation, which confirms the asker's computation.
-/

namespace OMA.S_mo_445490

/-- The Fuchsian operator with singularities `α β γ δ` and exponents `(a₁,a₂)`, ... :
`w'' + (Σ (1-e₁-e₂)/(z-s)) w' + (Σ e₁ e₂ p'(s)/(z-s)) w / p(z)`, `p = (z-α)(z-β)(z-γ)(z-δ)`. -/
noncomputable def fuchsOp (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv w) z
    + ((1 - a₁ - a₂) / (z - α) + (1 - b₁ - b₂) / (z - β) + (1 - c₁ - c₂) / (z - γ)
        + (1 - d₁ - d₂) / (z - δ)) * deriv w z
    + ((a₁ * a₂ * ((α - β) * (α - γ) * (α - δ)) / (z - α)
        + b₁ * b₂ * ((β - α) * (β - γ) * (β - δ)) / (z - β)
        + c₁ * c₂ * ((γ - α) * (γ - β) * (γ - δ)) / (z - γ)
        + d₁ * d₂ * ((δ - α) * (δ - β) * (δ - γ)) / (z - δ))
      / ((z - α) * (z - β) * (z - γ) * (z - δ))) * w z

/-- The Heun operator `y'' + (γ/t + δ/(t-1) + ε/(t-a)) y' + (α β t - q) / (t (t-1) (t-a)) y`. -/
noncomputable def heunOp (a q αH βH γH δH εH : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv y) t + (γH / t + δH / (t - 1) + εH / (t - a)) * deriv y t
    + ((αH * βH * t - q) / (t * (t - 1) * (t - a))) * y t

theorem main : ∀ (α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ),
    α < β → β < γ → γ < δ →
    a₁ + a₂ + b₁ + b₂ + c₁ + c₂ + d₁ + d₂ = 2 →
    ∀ (y : ℝ → ℝ), ContDiff ℝ 2 y → ∀ (z : ℝ), δ < z →
    let t : ℝ → ℝ := fun x => (x - α) / (β - α) * ((β - δ) / (x - δ))
    let g : ℝ → ℝ := fun x => ((x - α) / (x - δ)) ^ a₁ * ((x - β) / (x - δ)) ^ b₁
      * ((x - γ) / (x - δ)) ^ c₁
    let a : ℝ := t γ
    let q : ℝ :=
      -(a₁ + b₁) * (a₂ + b₂ - 1) * (β - δ) ^ 2 / ((α - β) * (γ - δ))
      + (a₁ * a₂ * (γ - α) + (β - δ) * (-a₁ * a₂ - a₁ * b₂ + a₁ - a₂ * b₁ + b₁)) / (γ - δ)
      + (β - δ) * (a₁ * a₂ + a₁ * b₂ - a₁ + a₂ * b₁ + b₁ * b₂ - b₁ + c₁ * c₂ - d₁ * d₂)
        / (α - β)
      - a₁ * a₂ - a₁ * c₂ + a₁ - a₂ * c₁ - c₁ * c₂ * (γ - δ) / (α - β) + c₁
    fuchsOp α β γ δ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ (fun x => g x * y (t x)) z
      = g z * (deriv t z) ^ 2 *
        heunOp a q (a₁ + b₁ + c₁ + d₁) (a₁ + b₁ + c₁ + d₂) (1 + a₁ - a₂) (1 + b₁ - b₂)
          (1 + c₁ - c₂) y (t z) := by
  sorry

end OMA.S_mo_445490
