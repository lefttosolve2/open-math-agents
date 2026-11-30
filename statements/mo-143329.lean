import Mathlib

/-!
# The product of two discrete Gaussian random variables has an exponential tail

Source: https://mathoverflow.net/questions/143329
-- Credit: @max-otc

Claim: for independent discrete Gaussian random variables X₁ ← D_{s₁}, X₂ ← D_{s₂} on ℤ
(with D_s(x) = exp(-x²/s²) / ∑_{y ∈ ℤ} exp(-y²/s²)), the product X₁ X₂ has an exponential tail,
i.e. E exp(t |X₁ X₂|) < ∞ for some t > 0.
-/

namespace OMA.S_mo_143329

open MeasureTheory

/-- The unnormalized discrete Gaussian weight `ρ_s(x) = exp(-x²/s²)`. -/
noncomputable def discreteGaussianWeight (s : ℝ) (x : ℤ) : ℝ :=
  Real.exp (-(x : ℝ) ^ 2 / s ^ 2)

/-- The normalization constant `ρ_s(ℤ)`. -/
noncomputable def discreteGaussianNorm (s : ℝ) : ℝ :=
  ∑' x : ℤ, discreteGaussianWeight s x

/-- The discrete Gaussian law `D_s` on the integers. -/
noncomputable def discreteGaussian (s : ℝ) : Measure ℤ :=
  Measure.sum fun x : ℤ =>
    ENNReal.ofReal (discreteGaussianWeight s x / discreteGaussianNorm s) • Measure.dirac x

/-- The product of two independent discrete Gaussian variables has a finite exponential moment
for some positive exponent. -/
theorem main :
    ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
      ∃ t : ℝ, 0 < t ∧
        ∫⁻ p : ℤ × ℤ, ENNReal.ofReal (Real.exp (t * |(p.1 : ℝ) * (p.2 : ℝ)|)) ∂
          ((discreteGaussian s₁).prod (discreteGaussian s₂)) < ⊤ := by
  sorry

end OMA.S_mo_143329
