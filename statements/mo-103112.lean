import Mathlib

/-!
# Fourier inversion for the Riesz fractional Laplacian

MathOverflow 103112 asks for an operator recovering endpoint differences from the
fractional Laplacian on the real line and for a right inverse. We use the Plancherel
Fourier transform on the full L² multiplier domain. Endpoint evaluation uses
continuous representatives. The range condition specifies when reciprocal
multiplication gives an L² inverse.
https://mathoverflow.net/questions/103112
-/

open MeasureTheory Filter
open scoped FourierTransform

namespace OMA.S_mo_103112

noncomputable abbrev RealL2 := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def symbol (β ξ : ℝ) : ℂ :=
  (‖ξ‖ ^ (2 * β) : ℝ)

def HasFractionalLaplacian (β : ℝ) (u g : RealL2) : Prop :=
  ((𝓕 g : RealL2) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ symbol β ξ * ((𝓕 u : RealL2) : ℝ → ℂ) ξ

theorem main : ∀ β : ℝ, 0 < β →
    (∀ g : RealL2,
      (∃! u : RealL2, HasFractionalLaplacian β u g) ↔
        MemLp (fun ξ ↦ (symbol β ξ)⁻¹ * ((𝓕 g : RealL2) : ℝ → ℂ) ξ) 2 volume) ∧
    ∃ L : ℝ → ℝ → RealL2 → ℂ,
      ∀ (f : ℝ → ℂ), Continuous f → ∀ (hf : MemLp f 2 volume) (g : RealL2),
        HasFractionalLaplacian β (hf.toLp f) g →
        ∀ a b : ℝ, -L a b g = f b - f a := by
  sorry

end OMA.S_mo_103112
