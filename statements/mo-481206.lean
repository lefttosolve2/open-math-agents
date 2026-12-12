import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MathOverflow 481206: Nascent-delta behavior and operator norm of an arctan-phase Fourier kernel

For a smooth bounded function `G : ℝ → ℂ` and parameter `R > 0`, consider the integral kernel

`k_R(z, x) = (G(x) - G(z)) * ∫_{-∞}^{∞} exp(-i x k + i z R arctan(k / R)) (1 + k^2 / R^2)^{-1/2} dk`

restricted to the lattice `z = n / R` (`n ∈ ℤ`) and `x ∈ ℝ`, defining an integral operator from
`L^2(ℝ)` to the mesh-weighted lattice space `ℓ^2(R⁻¹ ℤ)`. MathOverflow question 481206 asks whether,
for a suitably nice smooth nonconstant function `G` (allowing further regularity or decay
restrictions on `G`), the `L^2(ℝ) → ℓ^2(R⁻¹ ℤ)` operator norm induced by `k_R` tends to `0` as
`R → ∞`.

Source: https://mathoverflow.net/questions/481206
Author: Qualearn
-/

namespace OMA.S_mo_481206

/-- The symmetric improper Fourier integral
`∫_{-∞}^{∞} exp(-i x k + i z R arctan(k / R)) (1 + k^2 / R^2)^{-1/2} dk`. -/
noncomputable def oscillatoryFactor (R z x : ℝ) : ℂ :=
  Filter.limUnder Filter.atTop fun M : ℝ =>
    ∫ k in (-M)..M,
      Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) +
        Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
      ((Real.sqrt (1 + k ^ 2 / R ^ 2) : ℝ) : ℂ)⁻¹

/-- The commutator-type integral kernel `k_R(z, x) = (G(x) - G(z)) * oscillatoryFactor R z x`. -/
noncomputable def integralKernel (G : ℝ → ℂ) (R z x : ℝ) : ℂ :=
  (G x - G z) * oscillatoryFactor R z x

/-- The integral operator with kernel `k_R(n / R, x)` maps `L^2(ℝ)` into the mesh-weighted space
`ℓ^2(R⁻¹ ℤ)` with operator norm at most `B`. -/
def HasOperatorNormBound (G : ℝ → ℂ) (R B : ℝ) : Prop :=
  0 ≤ B ∧
    ∀ f : ℝ → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume →
      Summable (fun n : ℤ =>
        ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ∧
      (1 / R) *
        (∑' n : ℤ,
          ‖∫ x : ℝ, integralKernel G R ((n : ℝ) / R) x * f x‖ ^ 2) ≤
        B ^ 2 * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2

/-- Does there exist a bounded nonconstant smooth function `G : ℝ → ℂ` (under any additional
smoothness or decay restrictions) for which the `L^2(ℝ) → ℓ^2(R⁻¹ ℤ)` operator norm of `k_R`
vanishes as `R → ∞`? -/
theorem main :
    ∃ G : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∃ M : ℝ, ∀ x : ℝ, ‖G x‖ ≤ M) ∧
      (∃ x y : ℝ, G x ≠ G y) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ R₀ : ℝ, 0 < R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → HasOperatorNormBound G R ε := by
  sorry

end OMA.S_mo_481206
