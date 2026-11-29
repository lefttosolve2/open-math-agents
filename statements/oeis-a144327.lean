import Mathlib

/-!
# OEIS A144327

Source: https://oeis.org/A144327
Credit: @Spectrus

The r-th s-gonal number is r + (s - 2) * (r * (r - 1) / 2).
At r = 4 and r = 19 this gives 4 + 6 * (s - 2) and
19 + 171 * (s - 2), respectively. The polygonal orders start at 3.

The source proposes infinitely many non-Mersenne exponents among these
primes, with all of them as a possible stronger conclusion.
-/

namespace OMA.S_oeis_a144327

def candidates : Set ℕ :=
  {p | p.Prime ∧ ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧
      p = 1 + (4 + 6 * (a - 2)) ∧
      p = 1 + (19 + 171 * (b - 2))}

theorem main :
    {p : ℕ | p ∈ candidates ∧ ¬ (2 ^ p - 1).Prime}.Infinite ∨
      (∀ p ∈ candidates, ¬ (2 ^ p - 1).Prime) := by
  sorry

end OMA.S_oeis_a144327
