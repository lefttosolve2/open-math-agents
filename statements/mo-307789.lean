import Mathlib

/-!
# MathOverflow 307789: Analytic continuation of a Dirichlet series with several complex variables

Source: https://mathoverflow.net/questions/307789
Credit: @YevhenDiachenko0

For `Re w₁, Re w₂ > 0` the post defines
`U(w₁,w₂;z₁,z₂) = ∏_p (1 - e^{z₁}/p^{1+w₁} - e^{z₂}/p^{1+w₂} + e^{z₁+z₂}/p^{1+w₁+w₂})` and
`V(w₁,w₂;z₁,z₂) = ζ(1+w₁)^{-e^{z₁}} ζ(1+w₂)^{-e^{z₂}} ζ(1+w₁+w₂)^{e^{z₁+z₂}}`, and asks about the
claim that `U/V` extends to a holomorphic function of `(w₁,w₂,z₁,z₂) ∈ ℂ⁴` on
`Re w₁ > -1/2, Re w₂ > -1/2`. `main` is that claim: some `F : ℂ⁴ → ℂ` is complex differentiable on
that open set and equals `U/V` wherever `Re w₁ > 0` and `Re w₂ > 0`.
Conventions: the products run over `Nat.Primes` (`tprod`); the complex power `ζ(s)^α` (`Re s > 1`)
is the branch given by the Euler product, `∏_p (1 - p^{-s})^{-α}` (principal powers of the factors,
which have positive real part), i.e. `exp(α log ζ(s))` with the Euler-product logarithm.
-/

namespace OMA.S_mo_307789

/-- `U(w₁,w₂;z₁,z₂)`, the Euler product from the question. -/
noncomputable def U (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (1 - Complex.exp z₁ / (p : ℂ) ^ (1 + w₁) - Complex.exp z₂ / (p : ℂ) ^ (1 + w₂)
    + Complex.exp (z₁ + z₂) / (p : ℂ) ^ (1 + w₁ + w₂))

/-- `ζ(s)^α` with the branch given by the Euler product, `∏_p (1 - p^{-s})^{-α}`. -/
noncomputable def zetaPow (s α : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) ^ (-α)

/-- `V(w₁,w₂;z₁,z₂) = ζ(1+w₁)^{-e^{z₁}} ζ(1+w₂)^{-e^{z₂}} ζ(1+w₁+w₂)^{e^{z₁+z₂}}`. -/
noncomputable def V (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  zetaPow (1 + w₁) (-Complex.exp z₁) * zetaPow (1 + w₂) (-Complex.exp z₂) *
    zetaPow (1 + w₁ + w₂) (Complex.exp (z₁ + z₂))

theorem main : ∃ F : ℂ × ℂ × ℂ × ℂ → ℂ,
    DifferentiableOn ℂ F {q | -1 / 2 < q.1.re ∧ -1 / 2 < q.2.1.re} ∧
    ∀ w₁ w₂ z₁ z₂ : ℂ, 0 < w₁.re → 0 < w₂.re →
      F (w₁, w₂, z₁, z₂) = U w₁ w₂ z₁ z₂ / V w₁ w₂ z₁ z₂ := by
  sorry

end OMA.S_mo_307789
