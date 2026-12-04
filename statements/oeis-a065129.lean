import Mathlib

/-!
# A065129: a(n) is the least m such that m/A003285(m) = n, or 0 if no such m exists.

Source: https://oeis.org/A065129
Credit: @bufoproover

The conjecture as written is that for every positive integer m divisible by
A003285(m), the number A003285(m) is even or belongs to A004613. The source also
suggests a reading about odd terms of A065129; the statement here follows the
written condition on A003285(m). ([oeis.org](https://oeis.org/A065129))

For nonsquare m, A003285(m) is the least positive period of the regular
continued fraction of √m after its integer part. The tail is indexed from 0,
starting with the first partial quotient after the integer part, and a period
must repeat the entire infinite tail. For square m the period length is 0. ([oeis.org](https://oeis.org/A003285))

A004613 consists of the positive divisors of 1 + 4 x² as x ranges over the
positive integers. ([oeis.org](https://oeis.org/A004613))
-/

namespace OMA.S_oeis_a065129

noncomputable def a003285 (m : ℕ) : ℕ :=
  let tail := (GenContFract.of (Real.sqrt (m : ℝ))).partDens
  Nat.nth
    (fun p => 0 < p ∧
      (∀ i : ℕ, tail.get? i ≠ none) ∧
      Function.Periodic (fun i : ℕ => tail.get? i) p)
    0

def inA004613 (k : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ k ∣ 1 + 4 * x ^ 2

theorem main :
    ∀ m : ℕ, 0 < m → a003285 m ∣ m →
      Even (a003285 m) ∨ inA004613 (a003285 m) := by
  sorry

end OMA.S_oeis_a065129
