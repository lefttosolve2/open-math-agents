import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A finite formula for Gessel's P-partition recurrence

The polynomials in Ira Gessel's question are enumerated by matchings of a
path. An edge indexed by its right endpoint `i` has weight `i * X - 1`.
An unmatched vertex has weight 2, except that the first vertex has weight 1.

Source: https://mathoverflow.net/questions/476259
-/

open scoped BigOperators

namespace OMA.S_mo_476259

/-- The recurrence from MathOverflow, rearranged to compute the next term. -/
noncomputable def gessel : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * gessel (n + 1) +
      (Polynomial.C (Int.ofNat (n + 1)) * Polynomial.X - 1) * gessel n

/-- The admissible edge sets are exactly the matchings of the path. -/
def admissible (s : Finset ℕ) : Prop :=
  0 ∉ s ∧ ∀ i ∈ s, i + 1 ∉ s

/-- Assign each selected edge its weight at the right endpoint only. -/
noncomputable def vertexWeight (s : Finset ℕ) (i : ℕ) : Polynomial ℤ :=
  if i ∈ s then Polynomial.C (Int.ofNat i) * Polynomial.X - 1
  else if i + 1 ∈ s then 1
  else if i = 0 then 1
  else 2

noncomputable def matchingWeight (n : ℕ) (s : Finset ℕ) : Polynomial ℤ := by
  classical
  exact if admissible s then ∏ i ∈ Finset.range n, vertexWeight s i else 0

/-- A finite formula for every coefficient of the polynomial. -/
noncomputable def matchingFormula (n : ℕ) : Polynomial ℤ :=
  ∑ s ∈ (Finset.range n).powerset, matchingWeight n s

theorem main : ∀ n : ℕ, gessel n = matchingFormula n := by
  sorry

end OMA.S_mo_476259
