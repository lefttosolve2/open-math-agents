import Mathlib

/-!
# A379505: partitions of the divisors of n, plus an extra 1, into two sets of equal sum

Source: https://oeis.org/A379505
Credit: @MBMMurad

Name: "a(n) is the number of ways of partitioning the divisors of n into two disjoint sets with
equal sum, when an extra 1-divisor is added to the divisor set, and the two 1-divisors are
considered indistinguishable."

Conjectures (verbatim in the entry):
"Conjecture 1: For all n >= 1, a(A156942(n)) > 0." (The entry continues with a remark on
quasiperfect numbers, which is not part of the claim.)
"Conjecture 2: a(n) = 1 if and only if n = 2^k, with k >= 0."
A156942: "Odd abundant numbers whose abundance is odd."

Formalization notes:
* The multiset is `divisors n` plus one extra `1`. Since the two 1's are indistinguishable, a
  sub-multiset is given by the number `j ∈ {0, 1, 2}` of 1's it contains and a set `U` of divisors
  greater than 1. `halfCount n` counts the pairs `(j, U)` whose sum is half the total, i.e.
  `2 * (j + ∑ U) = σ(n) + 1`.
* An unordered partition into two parts is counted twice by `halfCount` (once per part), except
  for a part equal to its own complement, which happens only for `n = 1` (`{1} | {1}`). So
  `a 1 = 1` and `a n = halfCount n / 2` for `n ≥ 2`; this matches the entry's example
  "a(72) = 42/2 = 21".
* A156942 membership: `m` odd, `2m < σ(m)` (abundant) and `σ(m) - 2m` odd.
* Conjecture 2 is stated for the offset `n ≥ 1`.
* Reading check (Python mirror of these definitions): all 1799 terms of the b-file are reproduced,
  including a(18) = 2, a(36) = 5, a(72) = 21 from the examples.
* The entry says Conjecture 2 "is equal to the statement that there are neither quasiperfect
  numbers nor almost perfect (least deficient) numbers ... others than those given by A000079".
  This statement formalizes the entry's Conjecture 2 itself, as written, not that reformulation.
-/

namespace OMA.S_oeis_a379505

/-- The sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Pairs `(j, U)`, with `j ≤ 2` copies of `1` and a set `U` of divisors of `n` greater than `1`,
whose sum is half of `σ(n) + 1` (the divisors of `n` plus an extra `1`). -/
def halfCount (n : ℕ) : ℕ :=
  ((Finset.range 3 ×ˢ (n.divisors.erase 1).powerset).filter fun x =>
    2 * (x.1 + ∑ d ∈ x.2, d) = sigma n + 1).card

/-- A379505(n) for `n ≥ 1`: unordered partitions into two parts of equal sum. -/
def a (n : ℕ) : ℕ := if n = 1 then 1 else halfCount n / 2

/-- A156942: odd abundant numbers whose abundance `σ(m) - 2m` is odd. -/
def InA156942 (m : ℕ) : Prop := Odd m ∧ 2 * m < sigma m ∧ Odd (sigma m - 2 * m)

/-- Conjectures 1 and 2 of A379505. -/
theorem main :
    (∀ m : ℕ, InA156942 m → 0 < a m) ∧
      (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ ∃ k : ℕ, n = 2 ^ k)) := by
  sorry

end OMA.S_oeis_a379505
