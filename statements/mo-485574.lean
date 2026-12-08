import Mathlib

/-!
# An explicit logarithm of the odd cosine-to-sine unitary

Source: https://mathoverflow.net/questions/485574
Credit: @alecdibble

The specified action on the odd cosine basis determines the operator on the
whole Hilbert space. To express the requested explicit logarithm, the formula
uses an isometric Fourier coordinate system, fixed on the same basis.
-/

namespace OMA.S_mo_485574

open MeasureTheory

noncomputable section

def intervalMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))

abbrev IntervalHilbert := Lp ℂ 2 intervalMeasure
abbrev SpectralHilbert := Lp ℂ 2 (volume : Measure ℝ)

local instance : IsFiniteMeasure intervalMeasure := by
  rw [intervalMeasure, isFiniteMeasure_restrict, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

def intervalVector (f : ℝ → ℝ) (hf : Continuous f) (hbound : ∀ x, |f x| ≤ 1) :
    IntervalHilbert :=
  have h : MemLp (fun x => (f x : ℂ)) 2 intervalMeasure :=
    MemLp.of_bound (Complex.continuous_ofReal.comp hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound x)
  h.toLp _

def cosine (k : ℕ) : IntervalHilbert :=
  intervalVector (fun x => Real.cos ((2 * (k : ℝ) + 1) * x)) (by fun_prop)
    (fun _ => Real.abs_cos_le_one _)

def sine (k : ℕ) : IntervalHilbert :=
  intervalVector (fun x => Real.sin ((2 * (k : ℝ) + 1) * x)) (by fun_prop)
    (fun _ => Real.abs_sin_le_one _)

/-- Fourier transform of the cosine after the coordinate change
(x = \arctan(e^u)) and multiplication by the square root Jacobian. -/
def spectralCosine (k : ℕ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) *
    ∫ u : ℝ, Complex.exp (-Complex.I * (ξ * u : ℝ)) *
      ((Real.exp (u / 2) / Real.sqrt (1 + Real.exp (2 * u))) *
        Real.cos ((2 * (k : ℝ) + 1) * Real.arctan (Real.exp u)) : ℝ)

def phase (ξ : ℝ) : ℝ := -Real.arctan (Real.sinh (Real.pi * ξ))

theorem main :
    ∃ (A : IntervalHilbert →L[ℂ] IntervalHilbert)
      (W : IntervalHilbert ≃ₗᵢ[ℂ] SpectralHilbert),
      IsSelfAdjoint A ∧
      (∀ k, (W (cosine k) : ℝ → ℂ) =ᵐ[volume] spectralCosine k) ∧
      (∀ f : IntervalHilbert, (W (A f) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => (phase ξ : ℂ) * W f ξ) ∧
      ∀ k, NormedSpace.exp (Complex.I • A) (cosine k) = sine k := by
  sorry

end

end OMA.S_mo_485574
