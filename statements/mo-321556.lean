import Mathlib

/-!
# Isoperimetric inequality for the convex hull of a closed curve

Sources: https://mathoverflow.net/a/322726 and
https://doi.org/10.1090/S0002-9947-10-04734-3, Tilli (2010), Corollary 1.3.
Credit: @mcnutt1414

This states the convex-hull bound cited in the answer to Question 1, in all
ambient dimensions at least two. The set is connected, as in the cited
paper. This hypothesis also holds for the image of a continuous closed
curve and is essential for the bound on its convex hull.
-/

namespace OMA.S_mo_321556

open MeasureTheory

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact C → IsConnected C →
      (n.factorial : ENNReal) ^ 2 * volume (convexHull ℝ C) ≤
        (Measure.euclideanHausdorffMeasure 1 C) ^ n := by
  sorry

end OMA.S_mo_321556
