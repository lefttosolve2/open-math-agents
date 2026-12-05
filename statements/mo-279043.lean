import Mathlib

/-! # Alternative Interpretation of the Schwarzian Derivative
https://mathoverflow.net/questions/279043

On the affine chart over a complex algebra with a fourth-order nilpotent,
the third Taylor jet differs from the osculating homography by the cubic
coefficient f' S(f)/6. The homography's denominator is normalized to 1 at
the base point (the variable is the increment from that point).
-/
namespace OMA.S_mo_279043

noncomputable def schwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv (deriv f)) z / deriv f z -
    (3 / 2 : ℂ) * (deriv (deriv f) z / deriv f z) ^ 2

noncomputable def jet (R : Type*) [CommRing R] [Algebra ℂ R]
    (f : ℂ → ℂ) (z : ℂ) (t : R) : R :=
  algebraMap ℂ R (f z) + algebraMap ℂ R (deriv f z) * t +
    algebraMap ℂ R (deriv (deriv f) z / 2) * t ^ 2 +
    algebraMap ℂ R (deriv (deriv (deriv f)) z / 6) * t ^ 3

theorem main : ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → deriv f z ≠ 0 →
    ∃ a b c : ℂ, a - b * c ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (t : R), t ^ 4 = 0 →
        IsUnit (algebraMap ℂ R c * t + 1) ∧
        (algebraMap ℂ R c * t + 1) *
          (jet R f z t - algebraMap ℂ R (deriv f z * schwarzian f z / 6) * t ^ 3) =
          algebraMap ℂ R a * t + algebraMap ℂ R b := by
  sorry

end OMA.S_mo_279043