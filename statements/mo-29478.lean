import Mathlib

/-!
# Trigonometry related to Rogers–Ramanujan identities

Source: https://mathoverflow.net/questions/29478
Credit: @mikaeldusenne

The affirmative, pointwise form of the question: the finite expression may
depend on n, k, and j. The author's July 17, 2010 clarification permits both
signs and repeated indices. Nonempty inner products follow the source-linked
2021 Sage computation. Outer products may be empty; denominators must be nonzero.
-/

namespace OMA.S_mo_29478

noncomputable def bracket (n k m : ℕ) : ℝ :=
  Real.sin (Real.pi * (m : ℝ) / ((n * k + 1 : ℕ) : ℝ))

/-- The sine factorial, with the empty product `[0]! = 1`. -/
noncomputable def sineFactorial (n k m : ℕ) : ℝ :=
  ∏ r ∈ Finset.Icc 1 m, bracket n k r

noncomputable def a (n k i : ℕ) : ℝ :=
  sineFactorial n k (i + k - 2) * sineFactorial n k (n - i + k - 2) /
    (sineFactorial n k (k - 2) * sineFactorial n k (n + k - 2))

noncomputable def A (n k j : ℕ) : ℝ :=
  1 - bracket n k (k - 1) * bracket n k (n + k - 1) /
    (bracket n k (j + k - 1) * bracket n k (n - j + k - 1))

/-- A permitted factor: either sign, with any positive number of occurrences
of indices from 1 through n-1. The list allows repeated indices. -/
def IsFactor (n k : ℕ) (r : ℝ) : Prop :=
  ∃ s : List ℕ, s ≠ [] ∧ (∀ i ∈ s, 1 ≤ i ∧ i < n) ∧
    (r = 1 - (s.map (a n k)).prod ∨ r = 1 + (s.map (a n k)).prod)

/-- Products and quotients with arbitrary repetitions of permitted factors. -/
def Representable (n k : ℕ) (x : ℝ) : Prop :=
  ∃ u v : List ℝ, (∀ r ∈ u, IsFactor n k r) ∧
    (∀ r ∈ v, IsFactor n k r) ∧ v.prod ≠ 0 ∧ x = u.prod / v.prod

theorem main : ∀ n k : ℕ, 2 ≤ n → 2 ≤ k →
    ∀ j : ℕ, 1 ≤ j → j < n → Representable n k (A n k j) := by
  sorry

end OMA.S_mo_29478

