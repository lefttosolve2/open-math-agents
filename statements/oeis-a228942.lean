import Mathlib

/-
# A228942: Decompositions of highly composite numbers into two highly abundant numbers

The entry counts the unordered representations of the n-th highly composite
number as a sum of two highly abundant numbers.  A highly composite number is
a record holder for the divisor count: d(n) > d(m) for every m < n (A002182).
A highly abundant number is a record holder for the divisor sum: sigma(n) >
sigma(m) for every m < n (A002093).  The sequence starts 0, 1, 2, 2, 3, 4,
and the stated conjecture is that it is always positive for n >= 2, analogous
to the strong Goldbach conjecture (compare A045917).

This is formalized as: every highly composite number n >= 2 is the sum of two
highly abundant numbers.

Numerically, with divisor counts and divisor sums tabulated up to 10000000,
the first 47 published terms are reproduced exactly, including the stated
example a(6) = 4 since 24 = 4 + 20 = 6 + 18 = 8 + 16 = 12 + 12.  The highly
abundant set below 10000000 has 313 elements and the largest highly composite
number reached there is 8648640.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a228942

noncomputable def divisorCount (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n).card

noncomputable def divisorSum (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n).sum (fun d => d)

noncomputable def isHighlyComposite (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < n → divisorCount m < divisorCount n

noncomputable def isHighlyAbundant (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < n → divisorSum m < divisorSum n

theorem main :
    ∀ n : ℕ, isHighlyComposite n → 2 ≤ n →
      ∃ a b : ℕ, isHighlyAbundant a ∧ isHighlyAbundant b ∧ a + b = n := by
  sorry

end OMA.S_oeis_a228942
