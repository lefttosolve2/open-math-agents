import Mathlib

open scoped Real
open Complex MeasureTheory

namespace OMA.S_mo_225507

/-- The modified Bessel function of the second kind `K_μ(x)` for complex order `μ`
and positive real argument `x`, defined via its convergent integral representation
`K_μ(x) = ∫_{0}^{∞} exp(-x cosh u) cosh(μ u) du`. -/
noncomputable def besselK (μ : ℂ) (x : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-x * Real.cosh u) : ℂ) * Complex.cosh (μ * (u : ℂ))

/-- The open vertical strip `I_δ = {μ ∈ ℂ | -1/2 + δ < Re μ < 1/2 - δ}`. -/
def orderStrip (δ : ℝ) : Set ℂ :=
  {μ : ℂ | -(1 / 2 : ℝ) + δ < μ.re ∧ μ.re < (1 / 2 : ℝ) - δ}

/-- Does there exist, for every `0 < δ < 1`, a real polynomial `P_δ` such that
`sup_{y > 0} y^{1/2} |K_μ(2 π y)| / |K_μ(2 π)| < P_δ(Im μ)` for all `μ ∈ I_δ`
(with `K_μ(2 π) ≠ 0`)? -/
theorem main :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ P : Polynomial ℝ, ∀ μ ∈ orderStrip δ, besselK μ (2 * Real.pi) ≠ 0 →
        (⨆ y : Set.Ioi (0 : ℝ),
          (y : ℝ) ^ ((1 : ℝ) / 2) * ‖besselK μ (2 * Real.pi * (y : ℝ))‖ /
            ‖besselK μ (2 * Real.pi)‖) < P.eval μ.im := by
  sorry

end OMA.S_mo_225507
