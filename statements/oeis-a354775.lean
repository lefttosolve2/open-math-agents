import Mathlib

/-!
# A354775: Indices where A354169 is the sum of two consecutive powers of 2.
Source: https://oeis.org/A354775

The first differences, beginning with difference number 9, have generating
function 48*(1+x)/(1-2*x^2). Both coefficients in pair j are 48 * 2^j.

The proof follows the chunk structure that De Vlieger, Scheuerle, Sigrist, Sloane and Trump
prove for A354169 (The Binary Two-Up Sequence, arXiv:2209.04108, Theorem 4.1). That paper does
not state this generating function, which is derived here from the structure.
-/

namespace OMA.S_oeis_a354775

/-- The greedy binary two-up sequence (A354169, offset 0).
At index n the final floor(n/2) prior terms must be disjoint from the new term. -/
noncomputable def binaryTwoUp (n : ℕ) : ℕ :=
  sInf {m : ℕ | (∀ i : Fin n, m ≠ binaryTwoUp i.val) ∧
    (∀ i : Fin n, (n + 1) / 2 ≤ i.val → m &&& binaryTwoUp i.val = 0)}
termination_by n
decreasing_by all_goals exact i.isLt

/-- A354775 with the index shifted down by one for Nat.nth. -/
noncomputable def positions (j : ℕ) : ℕ :=
  Nat.nth (fun n => ∃ k : ℕ, binaryTwoUp n = 2 ^ k + 2 ^ (k + 1)) j

/-- Difference number j + 1 in the OEIS indexing. -/
noncomputable def difference (j : ℕ) : ℕ :=
  positions (j + 1) - positions j

theorem main : ∀ j : ℕ,
    difference (8 + 2 * j) = 48 * 2 ^ j ∧
    difference (9 + 2 * j) = 48 * 2 ^ j := by
  sorry

end OMA.S_oeis_a354775
