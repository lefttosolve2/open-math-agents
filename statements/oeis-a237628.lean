import Mathlib

/-!
# A237628: Goldbach coverings by finite prime sets

Source: https://oeis.org/A237628
Credit: @markbentzjr

A237628 is the smallest product of the primes in a finite set of primes such that every even
integer from `6` through `2 * n` is the sum of two members of the set, with reuse of the same
prime allowed. The sequence definition presupposes that such a finite covering set exists for
every `n ≥ 3`; that existence assertion is the Goldbach conjecture in this covering form.

Conventions:
- The phrase in the OEIS name "all numbers from 6 and 2n" is read as all even numbers from `6`
  through `2 * n` inclusive. This is the meaning stated in the OEIS comment and used in all the
  examples.
- The finite set represents the distinct prime factors of the product. Duplication is allowed in
  the summands, so the two chosen members `p` and `q` may be equal.
- `coveringProducts n` is the set of products of all finite prime sets covering the required
  interval. The infimum `a n` is total even if no covering set exists; the main theorem's
  `IsLeast` assertion says both that a covering set exists and that its least product is the
  sequence value.
- The source sequence starts at `n = 3`, matching the endpoint `2 * n = 6`.
-/

namespace OMA.S_oeis_a237628

/-- `primes` covers `n` when every even integer from `6` through `2 * n` is a sum of two
members of `primes`, repetition permitted. -/
def Covers (primes : Finset ℕ) (n : ℕ) : Prop :=
  (∀ p : ℕ, p ∈ primes → p.Prime) ∧
    ∀ m : ℕ, 6 ≤ m → m ≤ 2 * n → m % 2 = 0 →
      ∃ p q : ℕ, p ∈ primes ∧ q ∈ primes ∧ m = p + q

/-- All products attained by finite prime sets covering the even integers through `2 * n`. -/
def coveringProducts (n : ℕ) : Set ℕ :=
  {x | ∃ primes : Finset ℕ, Covers primes n ∧ x = primes.prod (fun p => p)}

/-- A237628 as an infimum of covering products. If there is no covering product this totalized
value is not meaningful; the main theorem rules that case out. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (coveringProducts n)

/-- The covering form of Goldbach's conjecture: for every admissible `n`, the least covering
product exists and is attained. -/
theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast (coveringProducts n) (a n) := by
  sorry

end OMA.S_oeis_a237628
