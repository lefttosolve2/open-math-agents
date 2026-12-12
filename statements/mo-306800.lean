import Mathlib

/-!
# Volume of bounded exterior products

Source: https://mathoverflow.net/questions/306800

Use the Gram determinant formula for the norm of the exterior product. The
requested Lebesgue volume in k copies of the n-dimensional ball is evaluated
by a recursion using only one-dimensional integrals and ordinary ball volumes.
For j < n the new variable t is distance to a j-dimensional plane. Its weight
is the area of a sphere of radius t in the orthogonal complement times the
volume of the ball cut out in the plane. Above dimension n every exterior
product vanishes. Ball volumes use the usual Euclidean normalization.
-/

namespace OMA.S_mo_306800

open MeasureTheory Set Metric
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Unnormalized radial weight with tangential dimension j and normal dimension d. -/
noncomputable def density (j d : ℕ) (r t : ℝ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) * volume (ball (0 : E d) 1) * ENNReal.ofReal (t ^ (d - 1)) *
    volume (ball (0 : E j) (Real.sqrt (r ^ 2 - t ^ 2)))

/-- The empty exterior product has norm one. Thresholds in the recursion are positive. -/
noncomputable def quadrature (n : ℕ) (r : ℝ) : ℕ → ℝ → ℝ≥0∞
  | 0, B => if 1 < B then 1 else 0
  | j+1, B => if j < n then
      ∫⁻ t in Ioo 0 r, quadrature n r j (B/t) * density j (n-j) r t
    else volume (ball (0 : E n) r) ^ (j+1)

theorem main :
    ∀ (n k : ℕ) (r B : ℝ), 0 < r → 0 < B →
      Measure.pi (fun _ : Fin k => (volume : Measure (E n)).restrict (ball 0 r))
        {x : Fin k → E n | Real.sqrt (Matrix.gram ℝ x).det < B} =
          quadrature n r k B := by
  sorry

end OMA.S_mo_306800
