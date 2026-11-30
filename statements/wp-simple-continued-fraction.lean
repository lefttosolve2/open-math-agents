import Mathlib

/-!
# Which irrational numbers have continued-fraction geometric means converging to Khinchin's constant?

Source: https://en.wikipedia.org/wiki/simple_continued_fraction
Credit: @mwhuss

Khinchin's theorem (1935), as stated in the Khinchin section of the source: there exists a
constant K (Khinchin's constant, K ≈ 2.685452001065…) such that for Lebesgue-almost every
real number x, the geometric mean of the first n coefficients a₁, …, aₙ of the simple
continued fraction of x converges to K as n → ∞. The source's open question — which
irrational numbers have their geometric means converge to K — is answered by this theorem
for almost every irrational.

Formalization. The coefficients come from the Gauss map T x = 1 / (x - ⌊x⌋): the n-th
coefficient is a n = ⌊T^[n] x⌋, n ≥ 1 (a 0 = ⌊x⌋ is the integer part and is EXCLUDED from
the means, matching the source, which averages a₁, …, aₙ; the geometric mean is therefore
defined from the coefficients with indices 1 … n, and its value at n = 0 is 1, which is
irrelevant to the limit along atTop). For irrational x every iterate T^[n] x with n ≥ 1
lies in (1, ∞), so a n ≥ 1 and the logarithms are of positive numbers. The definitions are
total on all of ℝ (division by 0 is 0 and Real.log 0 = 0 in Lean), which is harmless since
the theorem is an almost-everywhere statement.
-/

namespace OMA.S_wp_simple_continued_fraction

/-- The Gauss map T x = 1 / (x - ⌊x⌋); at an integer x this evaluates to 0. -/
noncomputable def gaussMap (x : ℝ) : ℝ := 1 / (x - ⌊x⌋)

/-- The n-th simple continued fraction coefficient of x: a n = ⌊T^[n] x⌋ as a natural
number (Int.toNat of the floor; for n ≥ 1 and irrational x this is at least 1). -/
noncomputable def cfCoeff (x : ℝ) (n : ℕ) : ℕ :=
  Int.toNat ⌊Nat.iterate gaussMap n x⌋

/-- Geometric mean of the first n continued fraction coefficients a 1, …, a n of x:
exp of the average of their logarithms. At n = 0 it equals 1 by convention. -/
noncomputable def geoMean (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, Real.log ((cfCoeff x (i + 1) : ℝ)))

/-- Khinchin's theorem: there exists a constant K such that for Lebesgue-almost every
x : ℝ, the geometric mean of the first n simple continued fraction coefficients of x
converges to K. -/
theorem main : ∃ K : ℝ,
    (fun x : ℝ => Filter.Tendsto (fun n : ℕ => geoMean x n) Filter.atTop (nhds K)) ∈
      MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  sorry

end OMA.S_wp_simple_continued_fraction
