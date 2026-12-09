import Mathlib

/-!
# MathOverflow 307789: Analytic continuation of a Dirichlet series with several complex variables

Formalizes the claim from MathOverflow 307789: for complex `w₁, w₂, z₁, z₂` with
`0 < w₁.re` and `0 < w₂.re`, define the Euler product
`U(w₁, w₂; z₁, z₂) := ∏' p, (1 - exp z₁ / p^(1+w₁) - exp z₂ / p^(1+w₂) + exp (z₁+z₂) / p^(1+w₁+w₂))`
and the zeta-factor product
`V(w₁, w₂; z₁, z₂) := ζ(1+w₁)^(-exp z₁) * ζ(1+w₂)^(-exp z₂) * ζ(1+w₁+w₂)^(exp (z₁+z₂))`
using the standard holomorphic branch of `log ζ(s)` on `1 < s.re`.
The claim asks whether `U / V` extends to a holomorphic function on the region
`{-1/2 < w₁.re ∧ -1/2 < w₂.re} × ℂ²`.
-/

namespace OMA.S_mo_307789

/-- The Euler product `U(w₁, w₂; z₁, z₂)` over all primes `p`. -/
noncomputable def U (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  ∏' p : Nat.Primes,
    (1 - Complex.exp z₁ / (p : ℂ) ^ (1 + w₁) - Complex.exp z₂ / (p : ℂ) ^ (1 + w₂) +
      Complex.exp (z₁ + z₂) / (p : ℂ) ^ (1 + w₁ + w₂))

/-- The standard holomorphic branch of `log (riemannZeta s)` on `{s | 1 < s.re}`,
defined via the Euler product logarithm series. -/
noncomputable def logZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-s))

/-- The standard holomorphic branch of `riemannZeta s ^ c` on `{s | 1 < s.re}`. -/
noncomputable def zetaPow (s c : ℂ) : ℂ :=
  Complex.exp (c * logZeta s)

/-- The comparison zeta-product `V(w₁, w₂; z₁, z₂)`. -/
noncomputable def V (w₁ w₂ z₁ z₂ : ℂ) : ℂ :=
  zetaPow (1 + w₁) (-Complex.exp z₁) *
    zetaPow (1 + w₂) (-Complex.exp z₂) *
    zetaPow (1 + w₁ + w₂) (Complex.exp (z₁ + z₂))

/-- The target four-variable complex domain `{ (w₁, w₂, z₁, z₂) | -1/2 < w₁.re ∧ -1/2 < w₂.re }`. -/
def halfPlaneRegion : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | -(1 : ℝ) / 2 < x.1.re ∧ -(1 : ℝ) / 2 < x.2.1.re}

/-- Claim from MathOverflow 307789: `U / V` extends holomorphically from `{0 < w₁.re ∧ 0 < w₂.re}`
to `halfPlaneRegion`. -/
theorem main :
    ∃ F : ℂ × ℂ × ℂ × ℂ → ℂ,
      DifferentiableOn ℂ F halfPlaneRegion ∧
      ∀ w₁ w₂ z₁ z₂ : ℂ, 0 < w₁.re → 0 < w₂.re →
        F (w₁, w₂, z₁, z₂) = U w₁ w₂ z₁ z₂ / V w₁ w₂ z₁ z₂ := by
  sorry

end OMA.S_mo_307789
