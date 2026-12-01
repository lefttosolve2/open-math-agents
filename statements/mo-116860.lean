import Mathlib

/-! # Spectrum of the normal operator associated to compactly supported spectral measures
Source: https://mathoverflow.net/questions/116860 -/

open Set MeasureTheory
namespace OMA.S_mo_116860

/-- `μ x` is the scalar measure of the normalized projection-valued measure
`E` at the vector `x`. The spectral integral of the coordinate is characterized
by the shifted norm-square identities: these are the usual spectral integral
isometry for the functions `w ↦ z - w`, and varying `z` recovers the diagonal
matrix elements of `A`, hence determines `A` by complex polarization. -/
theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Set ℂ → H →L[ℂ] H) (μ : H → Measure ℂ)
    (h_one : E univ = 1)
    (h_mul : ∀ s t : Set ℂ, MeasurableSet s → MeasurableSet t →
      E (s ∩ t) = E s * E t)
    (h_proj : ∀ s : Set ℂ, MeasurableSet s → IsSelfAdjoint (E s))
    (h_scalar : ∀ (x : H) (s : Set ℂ), MeasurableSet s →
      μ x s = ENNReal.ofReal (‖E s x‖ ^ 2))
    (K : Set ℂ) (hK : IsCompact K) (h_support : E K = 1)
    (A : H →L[ℂ] H)
    (h_integral : ∀ (x : H) (z : ℂ),
      ‖((algebraMap ℂ (H →L[ℂ] H) z - A) x)‖ ^ 2 =
        ∫ w, ‖z - w‖ ^ 2 ∂μ x),
    E (spectrum ℂ A) = 1 := by sorry

end OMA.S_mo_116860
