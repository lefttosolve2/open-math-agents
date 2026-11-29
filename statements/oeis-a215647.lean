import Mathlib

/-!
# Semiprime concatenations with one semiprime of each length

Source: https://oeis.org/A215647
Credit: @stoyanov-x

For each `n`, OEIS A215647 gives the smallest semiprime obtained by
concatenating a one-digit semiprime, a two-digit semiprime, and so on through
an `n`-digit semiprime. The source conjectures that such a semiprime always
exists.
-/

namespace OMA.S_oeis_a215647

/-- A semiprime is a product of two primes, with the factors allowed to be
equal. -/
def IsSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- Decimal concatenation of two natural numbers. -/
def concat (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 b) ++ Nat.digits 10 a)

/-- Concatenate a finite family in increasing index order. -/
def concatFamily {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => concat acc (p i)) 0

/-- `p` has exactly `d` decimal digits. -/
def hasDecimalLength (p d : ℕ) : Prop :=
  10 ^ (d - 1) ≤ p ∧ p < 10 ^ d

/-- **OEIS A215647 conjecture.** For every positive `n`, there is a
semiprime formed by concatenating semiprimes of lengths `1, 2, ..., n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p : Fin n → ℕ,
        (∀ i : Fin n,
          IsSemiprime (p i) ∧ hasDecimalLength (p i) (i + 1)) ∧
          IsSemiprime (concatFamily p) := by
  sorry

end OMA.S_oeis_a215647
