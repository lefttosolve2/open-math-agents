import Mathlib

/-!
# Slope of a digitized line: the golden-ratio slope has f(n, a, b) = O(1/n^2)
Source: https://mathoverflow.net/questions/55535

For real a, b and n >= 2 put nint x = floor (x + 1/2) and
  f(n,a,b) = min_{1<=i<j<=n} (nint(ja+b)-nint(ia+b)+1)/(j-i)
           - max_{1<=i<j<=n} (nint(ja+b)-nint(ia+b)-1)/(j-i).
The asker observes experimentally that f(n,a,b) = O(1/n^2) for generic (a,b) and asks for the rate.
Claim: for the explicit slope a = golden ratio and intercept b = 1/2 there is a constant C with
f(n,a,b) <= C/n^2 for every n >= 2 (a bounded-type slope, so the Khinchin-generic behaviour
observed numerically is confirmed rigorously for this explicit instance).
The minimum and maximum are written as sInf and sSup of the (finite) sets of pair values.
-/

namespace OMA.S_mo_55535

/-- nearest integer function -/
noncomputable def nint (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- the set of values `(nint(ja+b)-nint(ia+b)+1)/(j-i)`, `1 ≤ i < j ≤ n` -/
def upperSet (n : ℕ) (a b : ℝ) : Set ℝ :=
  {x | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
    x = (((nint (j * a + b) - nint (i * a + b) : ℤ) : ℝ) + 1) / ((j : ℝ) - i)}

/-- the set of values `(nint(ja+b)-nint(ia+b)-1)/(j-i)`, `1 ≤ i < j ≤ n` -/
def lowerSet (n : ℕ) (a b : ℝ) : Set ℝ :=
  {x | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
    x = (((nint (j * a + b) - nint (i * a + b) : ℤ) : ℝ) - 1) / ((j : ℝ) - i)}

/-- the quantity `f(n,a,b)` of the question -/
noncomputable def f (n : ℕ) (a b : ℝ) : ℝ := sInf (upperSet n a b) - sSup (lowerSet n a b)

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    f n Real.goldenRatio (1 / 2) ≤ C / (n : ℝ) ^ 2 := by
  sorry

end OMA.S_mo_55535
