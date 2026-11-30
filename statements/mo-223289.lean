import Mathlib

/-!
# Support of the distance between independent uniform points in two disks

https://mathoverflow.net/a/223307

As clarified in the discussion, the points are drawn from the disk interiors.
The answer gives the endpoints 1 and 5 for unit disks whose centers are
three units apart. This gives the full support for any common positive radius.
Restricted product area is proportional to the joint probability measure.
-/

namespace OMA.S_mo_223289

open Set Metric MeasureTheory

theorem main : ∀ (a b : ℂ) (r : ℝ), 0 < r →
    (Measure.map (fun p : ℂ × ℂ => dist p.1 p.2)
      (volume.restrict (ball a r ×ˢ ball b r))).support =
        Icc (max 0 (dist a b - 2 * r)) (dist a b + 2 * r) := by
  sorry

end OMA.S_mo_223289
