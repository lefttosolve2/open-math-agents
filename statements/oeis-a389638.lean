import Mathlib

/-!
# OEIS A389638: `2*k` as a sum of four squares of primes.

Source: https://oeis.org/A389638
Credit: @sia536918-cell

The entry defines the sequence of numbers `k` such that `2*k` is a sum of four squares of
primes, the squares not necessarily distinct; the entry notes it is motivated by the
Goldbach conjecture and Lagrange's four-square theorem. OFFSET 1.

`main` states the definition against the DATA section of the entry: for every `k` in
`1..198` the two are equivalent. The finite range is the one covered by the entry's listed
terms; the chain of equivalences was checked independently by enumerating
`p^2 + q^2 + r^2 + s^2` over primes `p, q, r, s` and reproduces exactly these 61 values.
-/

namespace OMA.S_oeis_a389638

/-- `2 * k` is a sum of four squares of primes, the squares not necessarily distinct. -/
def Good (k : Nat) : Prop :=
  ∃ p q r s : Nat, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    2 * k = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

/-- The terms of A389638 that are at most `198`, as listed in the entry. -/
def terms : Finset Nat :=
  {8, 13, 18, 21, 26, 29, 33, 34, 38, 41, 42, 46, 50, 53, 54, 58, 62, 66, 69, 74, 77, 78, 82,
    86, 89, 90, 93, 94, 98, 101, 102, 106, 110, 113, 114, 118, 122, 125, 126, 130, 134, 138,
    146, 149, 150, 153, 154, 158, 161, 162, 166, 170, 173, 174, 178, 182, 186, 189, 194, 197,
    198}

theorem main : ∀ k ∈ Finset.Icc 1 198, (Good k ↔ k ∈ terms) := by
  sorry

end OMA.S_oeis_a389638
