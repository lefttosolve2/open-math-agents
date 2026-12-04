import Mathlib

/-!
# A389364: Harshad numbers h (terms of A005349) such that A389235(h) + 2 = A055642(h) and A385105(h) is a 2 digit number with digit sum 10.

Source: https://oeis.org/A389364
Credit: @bufoproover

A Harshad number is a positive integer divisible by the sum of its decimal
digits. Digits are taken without leading zeros, and the decimal digit count
A055642 counts zero as one digit. ([oeis.org](https://oeis.org/A005349))

Starting at h, repeatedly divide the current value by its digit sum, stopping
at the first non-Harshad number or power of 10, including 10^0. Each exact
division performed counts as one step, including the division that produces
the terminal value. A389364 consists of the Harshad numbers for which the
step count plus 2 equals the digit count of h and the terminal value has
exactly two decimal digits whose sum is 10. ([oeis.org](https://oeis.org/A389235))

The conjecture names 9723402 and 74401740 as the last terms with really new
digits. Every term h strictly greater than 74401740 is conjectured to equal
m times 10^k for some earlier term m and some positive integer k. Terms are
specified by value rather than by index, so earlier means strictly smaller
in the increasing sequence. ([oeis.org](https://oeis.org/A389364))
-/

namespace OMA.S_oeis_a389364

def digitSum (n : ℕ) : ℕ :=
  (Nat.digits 10 n).sum

def digitCount (n : ℕ) : ℕ :=
  max 1 (Nat.digits 10 n).length

abbrev IsHarshad (n : ℕ) : Prop :=
  0 < n ∧ digitSum n ∣ n

def harshadIteration (n : ℕ) : ℕ × ℕ :=
  if h : IsHarshad n ∧ 1 < digitSum n then
    let result := harshadIteration (n / digitSum n)
    (result.1 + 1, result.2)
  else
    (0, n)
termination_by n
decreasing_by
  exact Nat.div_lt_self h.1.1 h.2

def IsTerm (h : ℕ) : Prop :=
  let result := harshadIteration h
  IsHarshad h ∧ result.1 + 2 = digitCount h ∧
    digitCount result.2 = 2 ∧ digitSum result.2 = 10

theorem main :
    ∀ h : ℕ, 74401740 < h → IsTerm h →
      ∃ m k : ℕ, m < h ∧ IsTerm m ∧ 0 < k ∧ h = m * 10 ^ k := by
  sorry

end OMA.S_oeis_a389364
