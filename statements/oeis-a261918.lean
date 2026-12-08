import Mathlib

/-!
# A261918: Numbers which in base 5 are neither palindromes nor the sum of two palindromes.

Source: https://oeis.org/A261918
Credit: @moopmopper

Comment in the entry: The terms less than 20000, and conjecturally all terms, are the sum of
three base 5 palindromes.

Conventions:
* A natural number is a base-5 palindrome when its base-5 digit list `Nat.digits 5 n` equals
  its reverse. Since `Nat.digits 5 0 = []`, the number 0 counts as a palindrome, and so do the
  single digits 1, 2, 3, 4.
* Sums of two or three palindromes may repeat a summand and may use the summand 0. As 0 is a
  palindrome, 0 is not a term, and for n >= 1 allowing the summand 0 changes nothing, since
  p + 0 = p is itself a palindrome. For a term n every representation as a sum of three
  palindromes automatically has three positive summands, as otherwise n would be a sum of two.
* The claim formalized: every natural number that is neither a base-5 palindrome nor a sum of
  two base-5 palindromes is a sum of three base-5 palindromes.
* The claim is now known: Cilleruelo, Luca and Baxter (Every positive integer is a sum of three
  palindromes, Math. Comp. 87 (2018)) proved that for every base g >= 5 every positive integer
  is a sum of three base-g palindromes, which implies it. It is stated here as in the entry.
* Sanity check (Python, same definition): there are 6157 terms below 20000, starting
  11, 17, 23, 51, 141, 146, 147, 149, 151, 153; all of them are in the entry's b-file and each
  is a sum of three base-5 palindromes. The b-file (6235 terms below 20000) and the DATA also
  list 78 numbers that are in fact sums of two base-5 palindromes, the first being
  131 = 12 + 119 (22 + 434 in base 5) and 181 = 57 + 124 (212 + 444 in base 5); the companion
  b-file of A261917 correspondingly lists 222 genuine palindromes, such as 126 (1001 in base 5),
  as non-palindromes. These look like errors in the entry rather than a different convention:
  no choice about 0 or single digits reproduces them.
-/

namespace OMA.S_oeis_a261918

/-- `n` is a palindrome in base 5: its base-5 digits read the same in both directions.
(`Nat.digits 5 0 = []`, so 0 counts as a palindrome.) -/
def IsPal5 (n : ℕ) : Prop := (Nat.digits 5 n).reverse = Nat.digits 5 n

/-- `n` is a term of A261918: it is neither a base-5 palindrome nor a sum of two base-5
palindromes. -/
def IsTerm (n : ℕ) : Prop :=
  ¬ IsPal5 n ∧ ¬ ∃ a b : ℕ, IsPal5 a ∧ IsPal5 b ∧ a + b = n

theorem main : ∀ n : ℕ, IsTerm n →
    ∃ a b c : ℕ, IsPal5 a ∧ IsPal5 b ∧ IsPal5 c ∧ a + b + c = n := by
  sorry

end OMA.S_oeis_a261918
