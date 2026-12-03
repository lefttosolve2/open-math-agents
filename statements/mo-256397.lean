import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Largest mass in a randomly shifted cubical tessellation

Source: https://mathoverflow.net/questions/256397

Use the ambient dimension in the post (the sphere is a circle for d = 2).
The grid shift is uniform on one fundamental cube. The first conclusion
gives a lower bound for the expected largest fraction in every dimension,
valid for the normalized surface measure because it is carried by the
box [-1,1]^d. For L > 2 its real form is (1 - 2/L)^d; the expected fraction
is at most one. For fixed dimension it therefore tends to one as L grows.
The second conclusion gives the exact answer in dimension one, where
the sphere consists of two points of equal mass. It is 1/2 plus
max(L-2,0) divided by 2L. No assertion of an exact formula for d > 1 is made.
-/

namespace OMA.S_mo_256397

open Set MeasureTheory
open scoped ENNReal

noncomputable def cellIndex (L s x : ℝ) : ℤ := ⌊(x - s) / L⌋

noncomputable def largest {d : ℕ} (μ : Measure (Fin d → ℝ)) (L : ℝ)
    (s : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin d → ℤ, μ {x | ∀ i, cellIndex L (s i) (x i) = j i}

def shifts (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) := pi univ fun _ => Ioc 0 L

noncomputable def meanLargest {d : ℕ} (μ : Measure (Fin d → ℝ)) (L : ℝ) : ℝ≥0∞ :=
  (∫⁻ s in shifts d L, largest μ L s) / (ENNReal.ofReal L)^d

noncomputable def largestOne (L s : ℝ) : ℝ≥0∞ :=
  if cellIndex L s (-1) = cellIndex L s 1 then 1 else 1/2

theorem main :
    (∀ (d : ℕ) (L : ℝ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      0 < L → μ (pi univ fun _ => Icc (-1 : ℝ) 1) = 1 →
      Measurable (largest μ L) ∧
      (ENNReal.ofReal (L - 2))^d / (ENNReal.ofReal L)^d ≤ meanLargest μ L ∧
      meanLargest μ L ≤ 1) ∧
    (∀ L : ℝ, 0 < L →
      (∫⁻ s in Ioc 0 L, largestOne L s) / ENNReal.ofReal L =
        (ENNReal.ofReal L / 2 + ENNReal.ofReal (L-2) / 2) / ENNReal.ofReal L) := by
  sorry

end OMA.S_mo_256397
