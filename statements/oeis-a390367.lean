import Mathlib

/-!
# A390367: The final prime number in the base n sequence when starting from 2 and creating the smallest unused prime number, when read in base n, by removing, changing, or adding one digit.

Source: https://oeis.org/A390367
Credit: @moopmopper

Comment in the entry: It is conjectured that the sequence of primes in base n terminates for
all n.

Conventions:
* The base-n sequence (n >= 2, the entry's offset) starts at 2; each next term is the smallest
  prime, not among the terms so far, whose base-n representation is obtained from that of the
  previous term by removing, changing, or adding one digit (0 to n-1) anywhere. As the entry
  says, leading zeros left after an edit are dropped; this is automatic here because a
  number is read off its edited digit list with `Nat.ofDigits`, which ignores leading zeros.
  Changing the leading digit to 0 or adding a leading 0 is thus allowed and harmless.
* Digit lists are Mathlib's `Nat.digits n` (least significant digit first, no leading zeros);
  deleting, replacing or inserting one entry of this list is the same operation as on the
  usual most-significant-first representation.
* The sequence terminates means: after finitely many terms, the last term has no prime
  neighbour (one edit away) that is not already a term. This is stated as the existence of a
  finite list s = [s(0), ..., s(K)] with s(0) = 2, each s(i+1) the least unused prime
  neighbour of s(i), and every prime neighbour of s(K) already in s. Since every step of the
  sequence is forced, such a list is exactly the whole (finite) sequence.
* Sanity check: a direct computer run of this greedy rule terminates with final prime 13, 53,
  2557, 12239, 653, 5059, 5861 in bases 2, 3, 4, 5, 7, 11, 13, matching the entry's terms
  a(2), a(3), a(4), a(5), a(7), a(11), a(13).
-/

namespace OMA.S_oeis_a390367

/-- `M` arises from the digit list `L` by one edit in base `b`: deleting one entry, replacing
one entry by a digit `d < b`, or inserting a digit `d < b` at any position. -/
def OneEdit (b : ℕ) (L M : List ℕ) : Prop :=
  (∃ u v : List ℕ, ∃ x : ℕ, L = u ++ x :: v ∧ M = u ++ v) ∨
  (∃ u v : List ℕ, ∃ x d : ℕ, d < b ∧ L = u ++ x :: v ∧ M = u ++ d :: v) ∨
  (∃ u v : List ℕ, ∃ d : ℕ, d < b ∧ L = u ++ v ∧ M = u ++ d :: v)

/-- `q` is obtained from `c` by removing, changing or adding one base-`b` digit (leading
zeros of the result are dropped, as `Nat.ofDigits` ignores them). -/
def IsNeighbor (b c q : ℕ) : Prop :=
  ∃ M : List ℕ, OneEdit b (Nat.digits b c) M ∧ q = Nat.ofDigits b M

/-- The base-`b` sequence terminates: there is a finite list `s` starting with `2` in which
each next entry is the least prime neighbour of the previous entry not among the entries so
far, and all prime neighbours of the last entry are already in `s`. -/
def Terminates (b : ℕ) : Prop :=
  ∃ s : List ℕ, s.head? = some 2 ∧
    (∀ i : ℕ, i + 1 < s.length →
      IsLeast {q : ℕ | q.Prime ∧ q ∉ s.take (i + 1) ∧ IsNeighbor b (s.getD i 0) q}
        (s.getD (i + 1) 0)) ∧
    (∀ q : ℕ, q.Prime → IsNeighbor b (s.getD (s.length - 1) 0) q → q ∈ s)

theorem main : ∀ b : ℕ, 2 ≤ b → Terminates b := by
  sorry

end OMA.S_oeis_a390367
