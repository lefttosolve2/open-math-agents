import Mathlib

/-!
# OEIS A081053: a prime plus the square of a prime.

Source: https://oeis.org/A081053
Credit: @sia536918-cell

The entry lists the numbers of the form `p ^ 2 + q` with `p` and `q` primes (the FORMULA
line states `a(n) = p^2 + q, p and q primes`), distinct and in increasing order; the entry
remarks that it was suggested by a Goldbach-type conjecture. OFFSET 1.

`main` states the definition against the DATA section of the entry, for every `k` in
`1..108` (the range covered by the entry's 68 listed terms). The two sides were checked
independently by enumerating `p ^ 2 + q` over primes and sorting the results.
-/

namespace OMA.S_oeis_a081053

/-- `k` is a prime plus the square of a prime. -/
def Good (k : Nat) : Prop :=
  ∃ p q : Nat, p.Prime ∧ q.Prime ∧ k = p ^ 2 + q

/-- The terms of A081053 that are at most `108`, as listed in the entry. -/
def terms : Finset Nat :=
  {6, 7, 9, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 26, 27, 28, 30, 32, 33, 35, 36, 38, 40,
    41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 56, 57, 60, 62, 63, 65, 66, 68, 70, 71, 72, 75,
    76, 77, 78, 80, 82, 83, 84, 86, 87, 88, 90, 92, 93, 96, 98, 101, 102, 104, 105, 106, 107,
    108}

theorem main : ∀ k ∈ Finset.Icc 1 108, (Good k ↔ k ∈ terms) := by
  sorry

end OMA.S_oeis_a081053
