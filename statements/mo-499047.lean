import Mathlib

/-!
# Distribution of the range of a 2d random walk excursion

Source: https://mathoverflow.net/questions/499047
Credit: @bufoproover

For simple symmetric random walk on ℤ × ℤ starting at the origin, let R be the
number of distinct sites visited before the walk first returns to the origin.
What can be said about the asymptotic behavior of P(R = n)? The source notes
that in one dimension this probability is 1 / (n(n + 1)) for positive integers
n when the origin is not counted, and asks in particular for an upper bound
in two dimensions.

The walk starts at time 0. Increment k takes the walk from time k to time
k + 1; the increments are independent and uniform on the four nearest-neighbor
steps. If T is the first positive return time, R counts the distinct sites
at times 1 ≤ k < T, so the origin is not counted. If the walk never returns,
set T = ∞ and R = ∞ by convention.

The pointwise upper bound stated here is
P(R = n) = O(log(log n) / (log n)^2) as n tends to infinity through the
natural numbers, with natural logarithms.
-/

namespace OMA.S_mo_499047

open MeasureTheory
open scoped BigOperators

def nearestNeighborSteps : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

noncomputable def walkMeasure : Measure (ℕ → ℤ × ℤ) :=
  Measure.infinitePi fun _ : ℕ =>
    (PMF.uniformOfFinset nearestNeighborSteps (by simp [nearestNeighborSteps])).toMeasure

def position (t : ℕ) (ω : ℕ → ℤ × ℤ) : ℤ × ℤ :=
  ∑ k ∈ Finset.range t, ω k

noncomputable def firstReturn : (ℕ → ℤ × ℤ) → ℕ∞ :=
  hittingAfter position ({0} : Set (ℤ × ℤ)) 1

noncomputable def excursionRange (ω : ℕ → ℤ × ℤ) : ℕ∞ :=
  let t := firstReturn ω
  if t = ⊤ then ⊤
  else ((Finset.Ico 1 t.toNat).image (fun k => position k ω)).card

theorem main :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => walkMeasure.real {ω | excursionRange ω = (n : ℕ∞)})
      (fun n : ℕ => Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2) := by
  sorry

end OMA.S_mo_499047
