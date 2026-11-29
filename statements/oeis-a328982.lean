import Mathlib

/-!
# A328982: the numbers k such that -k is a term of A328196

Source: https://oeis.org/A328982 (with https://oeis.org/A328196 and https://oeis.org/A328190)
Credit: @lewisosrs

A328982 (N. J. A. Sloane, Nov 2019), offset 1: sorted list of the numbers of the form 5m+2
(m >= 0) together with numbers of the form 5m-2+eps (m >= 1), where eps = 1 if the binary
expansion of m ends in an odd number of 0's and is otherwise 0. It begins
2, 3, 7, 9, 12, 13, 17, 18, 22, 23, 27, 29, 32, 33, 37, 39, ...

Conjecture (from the entry): these are the numbers k such that -k is a term of A328196.

A328196 (offset 1) is the sequence of first differences a(n) = A328190(n+1) - A328190(n),
where A328190 (Peter Kagey, Oct 2019, offset 1) is the lexicographically earliest infinite
sequence of distinct positive integers such that the sequence and its first differences have
no values in common. A328190 begins 1, 3, 7, 5, 11, 8, 17, 10, ... and A328196 begins
2, 4, -2, 6, -3, 9, -7, 12, ...

Formalization notes.
* A328190 is modelled exactly as in the merged statement statements/oeis-a328196.lean: a
  sequence is a function `f : ℕ → ℤ` read at indices n >= 1 (the value at 0 is ignored);
  `Admissible f` says the terms are positive and pairwise distinct, the first differences
  f(n+1) - f(n) (n >= 1) are pairwise distinct, and no term equals a first difference (the
  distinctness of the differences is what the data of A328190 uses: otherwise the earliest
  sequence would begin 1, 3, 5); `IsA328190 f` says f is admissible and no admissible
  sequence is lexicographically smaller. Such an f is unique on indices n >= 1.
* The terms of A328982 are positive integers, so k ranges over ℕ. The value 0 is in neither
  set: every term of A328982 is at least 2, and a first difference of a sequence with
  distinct terms is never 0.
* The order of a sorted list is determined by its set of terms, so the conjecture is stated as
  the equality of the set of terms of A328982 with the set of k such that -k is a term of
  A328196 (that is, -k = A328190(n+1) - A328190(n) for some n >= 1).
* The binary expansion of m >= 1 ends in exactly padicValNat 2 m zeros, so eps reads
  Odd (padicValNat 2 m).
* As in the merged A328196 statement, the theorem also asserts that A328190 exists, so that the
  claim about it is not vacuous.
* Checked numerically: with this definition the greedy sequence reproduces the data of
  A328190, A328196 and A328982, and the two sets agree up to 24999 (first 40000 terms).
-/

namespace OMA.S_oeis_a328982

/-- Positive, distinct terms; distinct first differences; no term is a first difference. -/
def Admissible (f : ℕ → ℤ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m = f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f (m + 1) - f m = f (n + 1) - f n → m = n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → f m ≠ f (n + 1) - f n)

/-- `g` is lexicographically smaller than `f` (indices from 1). -/
def LexLt (g f : ℕ → ℤ) : Prop :=
  ∃ n, 1 ≤ n ∧ (∀ k, 1 ≤ k → k < n → g k = f k) ∧ g n < f n

/-- `f` is the lexicographically earliest admissible sequence, i.e. A328190. -/
def IsA328190 (f : ℕ → ℤ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ¬ LexLt g f

/-- eps(m): 1 if the binary expansion of m ends in an odd number of zeros, otherwise 0. -/
def eps (m : ℕ) : ℤ := if Odd (padicValNat 2 m) then 1 else 0

/-- The set of terms of A328982: the numbers 5m+2 (m >= 0) and 5m-2+eps(m) (m >= 1). -/
def A328982 : Set ℕ :=
  {k | (∃ m : ℕ, (k : ℤ) = 5 * m + 2) ∨ (∃ m : ℕ, 1 ≤ m ∧ (k : ℤ) = 5 * m - 2 + eps m)}

theorem main :
    (∃ f, IsA328190 f) ∧
    ∀ f, IsA328190 f →
      A328982 = {k : ℕ | ∃ n, 1 ≤ n ∧ f (n + 1) - f n = -(k : ℤ)} := by
  sorry

end OMA.S_oeis_a328982
