import Mathlib

/-!
# Centrally symmetric hexagons of area two thirds

Source: https://mathoverflow.net/questions/470946

For a convex body of area one, an affinely regular hexagon of area two thirds
exists (Besicovitch, as credited by Bárány in Discrete and Convex Geometry,
p. 434, and proved in Bollobás, The Art of Mathematics, Problem 76).

For arbitrary convex sets, exact attainment by a closed hexagon can fail, and
this is only a boundary effect. The open triangle of area one contains no compact
centrally symmetric subset of area two thirds, so it contains no closed
centrally symmetric hexagon of that area. The open hexagon with vertices at the
one-third points of the sides still lies in it and has area exactly two thirds.
Nevertheless any area strictly below two thirds is exceeded by a centrally
symmetric hexagon in every unit-area convex set, so the sharp lower bound on
the supremum is two thirds. The lower bounds use the convex hull of six
explicitly paired vertices with nonzero determinant. Area is Lebesgue measure.
-/

namespace OMA.S_mo_470946

open MeasureTheory

def hexagon (c u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {c + u, c + u + v, c + v, c - u, c - u - v, c - v}

theorem main :
    (∀ K : ConvexBody (ℝ × ℝ), volume (K : Set (ℝ × ℝ)) = 1 →
      ∃ c u v : ℝ × ℝ,
        u.1 * v.2 - u.2 * v.1 ≠ 0 ∧
        hexagon c u v ⊆ (K : Set (ℝ × ℝ)) ∧
        volume (hexagon c u v) = (2 : ENNReal) / 3) ∧
    (∀ S : Set (ℝ × ℝ), Convex ℝ S → volume S = 1 →
      ∀ a : ℝ, a < 2 / 3 →
        ∃ c u v : ℝ × ℝ,
          u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ hexagon c u v ⊆ S ∧
          ENNReal.ofReal a < volume (hexagon c u v)) ∧
    (∃ S : Set (ℝ × ℝ), Convex ℝ S ∧ volume S = 1 ∧
      ∀ H : Set (ℝ × ℝ), IsCompact H → H ⊆ S →
        (∃ c : ℝ × ℝ, ∀ p ∈ H, (2 : ℝ) • c - p ∈ H) →
        volume H < (2 : ENNReal) / 3) := by
  sorry

end OMA.S_mo_470946
