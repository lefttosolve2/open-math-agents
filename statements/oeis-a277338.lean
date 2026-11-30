import Mathlib

/-!
# A277338: Reverse and Add! sequence starting with 295

Source: https://oeis.org/A277338
Credit: @grokbotmath

The sequence is `a(0) = 295`, `a(n+1) = a(n) + A004086(a(n))`, where `A004086(m)` is `m` with its
decimal digits reversed (the "Reverse and Add!" map, A056964).

Conjecture (comment in A277338): "295 is conjectured to be the second smallest initial term which
does not lead to a palindrome. Also, 196 is possibly the smallest initial term which does not lead
to a palindrome."

Reading: an initial term `n` *leads to a palindrome* if some iterate obtained after at least one
application of the Reverse and Add! map is a decimal palindrome (the convention of A023108, which
lists the terms that apparently never do and contains palindromes such as 4994). The conjecture
states that 295 does not lead to a palindrome and that exactly one smaller initial term (namely
196, by the second sentence and A023108) does not lead to a palindrome either. We state the
first sentence: 295 is the second smallest element of the set of initial terms that never lead to
a palindrome, i.e. 295 belongs to it and exactly one smaller natural number does.
-/

namespace OMA.S_oeis_a277338

/-- `A004086`: the decimal digits of `m` reversed (leading zeros of the result dropped). -/
def digitRev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- The Reverse and Add! map `m ↦ m + reverse(m)` (A056964). -/
def revAdd (m : ℕ) : ℕ := m + digitRev m

/-- `m` is a palindrome in base 10. -/
def IsPalindrome (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- `n` never leads to a palindrome: no iterate after at least one step is a palindrome. -/
def NeverPalindrome (n : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → ¬ IsPalindrome (revAdd^[k] n)

/-- Conjecture: 295 is the second smallest initial term that never leads to a palindrome. -/
theorem main : NeverPalindrome 295 ∧ {n : ℕ | n < 295 ∧ NeverPalindrome n}.ncard = 1 := by
  sorry

end OMA.S_oeis_a277338
