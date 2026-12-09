import Mathlib

/-!
# Properties of a Sobolev bound

Source: https://mathoverflow.net/questions/233872
Credit: @SirMacke

For `f ∈ L²(ℝ³)` let `K := -Δ + 1`. The question considers
`A := inf_{f ∈ L²(ℝ³)} ‖K^{1/4} f‖₂² / ‖f‖_{5/2}²` and asks whether the function `f_c`
saturating the bound is a smooth, radial, non-negative, radially non-increasing real function.

Conventions of this formalization:
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)`, functions are complex valued (`L²(ℝ³)` as usual);
  the answer asks in particular that `f_c` be real.
* Mathlib's Fourier transform uses the kernel `exp(-2πi⟪x, ξ⟫)` and is unitary on `L²`
  (`MeasureTheory.Lp.fourierTransformₗᵢ`). With it, `-Δ` is the multiplier `4π²‖ξ‖²`, so
  `‖K^{1/4} f‖₂² = ∫ (1 + 4π²‖ξ‖²)^{1/2} |𝓕 f (ξ)|² dξ` (`kineticEnergy`, valued in `ℝ≥0∞`).
* The quotient is only meaningful for `f ≠ 0` with `‖K^{1/4} f‖₂ < ∞` (otherwise it is
  `∞` or undefined); the infimum is taken over those `f` (on them `‖f‖_{5/2}` is finite and
  positive, by the Sobolev embedding `H^{1/2}(ℝ³) ⊂ L^{5/2}(ℝ³)`).
* A minimizer is never unique (translates, `-f_c`, `e^{iθ} f_c` are minimizers too), so
  "the function `f_c` that saturates the bound" is read as: the infimum is attained by some
  `f_c` with the four listed properties. Smoothness and the other properties are asked of a
  representative of the `L²` class.
-/

namespace OMA.S_mo_233872

open MeasureTheory FourierTransform
open scoped ENNReal

/-- `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `‖K^{1/4} f‖₂² = ⟪f, (-Δ + 1)^{1/2} f⟫`, computed on the Fourier side. -/
noncomputable def kineticEnergy (f : Lp ℂ 2 (volume : Measure R3)) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (Real.sqrt (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) *
    ‖(𝓕 f : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2

/-- The quotient `‖K^{1/4} f‖₂² / ‖f‖_{5/2}²`. -/
noncomputable def quotient (f : Lp ℂ 2 (volume : Measure R3)) : ℝ≥0∞ :=
  kineticEnergy f / eLpNorm (f : R3 → ℂ) (5 / 2 : ℝ≥0∞) volume ^ 2

/-- The admissible functions: nonzero, with finite `‖K^{1/4} f‖₂`. -/
def Admissible (f : Lp ℂ 2 (volume : Measure R3)) : Prop :=
  f ≠ 0 ∧ kineticEnergy f < ⊤

/-- `A = inf_f ‖K^{1/4} f‖₂² / ‖f‖_{5/2}²`. -/
noncomputable def A : ℝ≥0∞ :=
  ⨅ (f : Lp ℂ 2 (volume : Measure R3)) (_ : Admissible f), quotient f

/-- The bound is saturated by a function `f_c` that is smooth, radial, non-negative, real
and radially non-increasing. -/
theorem main : ∃ f_c : Lp ℂ 2 (volume : Measure R3),
    Admissible f_c ∧ quotient f_c = A ∧
    ∃ φ : R3 → ℂ, (f_c : R3 → ℂ) =ᵐ[volume] φ ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      ∃ g : ℝ → ℝ, (∀ r : R3, φ r = (g ‖r‖ : ℂ)) ∧
        (∀ r : ℝ, 0 ≤ r → 0 ≤ g r) ∧
        AntitoneOn g (Set.Ici 0) := by
  sorry

end OMA.S_mo_233872
