import Mathlib

/-!
# The longest algebraic curve in a convex body

Source: https://mathoverflow.net/questions/152102
Credit: @max-otc

Let `Ω ⊂ ℝ²` be a convex body (compact, convex, non-empty interior). `L(d)` is the maximum, over
all plane algebraic curves `C` of degree `d`, of the length of `C ∩ Ω`. The question asks whether
`L(d) ≤ d * P(E) / 2`, where `P(E)` is the perimeter of the longest ellipse inscribed in `Ω`.

Conventions:
* A curve of degree `d` is the zero set of a nonzero real polynomial in two variables of total
  degree exactly `d`.
* Length is the 1-dimensional Hausdorff measure in the Euclidean plane.
* An ellipse is the image of the unit circle under an invertible affine map, and it is inscribed
  in `Ω` if it is contained in `Ω`.
* `P(E)` is the supremum of the perimeters of inscribed ellipses.
* The claim is stated for every convex body `Ω` and every `d`. Since `L(d)` is a maximum, it is
  expressed as: every curve of degree `d` has length in `Ω` at most `d * P(E) / 2`.
-/

namespace OMA.S_mo_152102

/-- The Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The algebraic curve defined by the zero set of a polynomial. -/
def curve (p : MvPolynomial (Fin 2) ℝ) : Set E2 :=
  {x | MvPolynomial.eval (fun i => x i) p = 0}

/-- The perimeter of the longest ellipse inscribed in `Ω`, as a supremum of perimeters
of ellipses (images of the unit circle under invertible affine maps) contained in `Ω`. -/
noncomputable def longestEllipse (Ω : Set E2) : ENNReal :=
  ⨆ (f : E2 ≃ᵃ[ℝ] E2) (_ : f '' Metric.sphere (0 : E2) 1 ⊆ Ω),
    MeasureTheory.Measure.hausdorffMeasure 1 (f '' Metric.sphere (0 : E2) 1)

theorem main :
    ∀ Ω : Set E2, Convex ℝ Ω → IsCompact Ω → (interior Ω).Nonempty →
      ∀ d : ℕ, ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → p.totalDegree = d →
        MeasureTheory.Measure.hausdorffMeasure 1 (curve p ∩ Ω)
          ≤ (d : ENNReal) * longestEllipse Ω / 2 := by
  sorry

end OMA.S_mo_152102
