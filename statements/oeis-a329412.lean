import Mathlib

/-!
# OEIS A329412: exactly two prime pair sums in every window of four

Source: https://oeis.org/A329412
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A329412 is the lexicographically earliest sequence of distinct positive numbers such that among
the pairwise sums of any four consecutive terms there are exactly two prime sums
(`1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, …`). Conjecture (M. F. Hasler): it is a
permutation of the positive integers.

Conventions:
* The sequence is indexed from `0` here: `a 0, a 1, …` are the OEIS terms `a(1), a(2), …`.
* "The pairwise sums of four consecutive terms `a n, …, a (n+3)`" are the six sums
  `a (n+i) + a (n+j)` with `0 ≤ i < j ≤ 3`, counted as pairs: "exactly two prime sums" means
  exactly two of these six pairs have a prime sum. (Counting distinct prime values instead
  disagrees with the OEIS data at the 7th term, so the pair count is the intended reading.)
* `Valid a`: all terms positive, pairwise distinct, and every window satisfies the condition.
  "Lexicographically earliest" means: `a` is valid, and for every valid `b` and every `n`, if
  `b` agrees with `a` before `n` then `a n ≤ b n`. Such an `a` is unique.
* "Permutation of the positive integers": since `a` is injective by validity, it remains to
  show that every positive integer occurs.
-/

namespace OMA.S_oeis_a329412

/-- Number of pairs `i < j` in the window `a n, …, a (n+3)` with prime sum. -/
def primeSums (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range 4 ×ˢ Finset.range 4).filter fun p =>
    p.1 < p.2 ∧ (a (n + p.1) + a (n + p.2)).Prime).card

/-- Distinct positive terms, with exactly two prime pair sums in every window of four. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ n, primeSums a n = 2

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n

/-- A329412 is a permutation of the positive integers. -/
theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a329412
