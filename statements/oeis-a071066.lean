import Mathlib

/-!
# A071066: Palindromic prime pyramid with a(1)=2 such that (number of digits in a(n+1)) = (number of digits in a(n)) + 6.

A row of the pyramid is a palindromic prime whose digit list extends the
previous row's digit list by exactly three digits on each side (six new
digits per step).  The Honaker–Caldwell conjecture is that this pyramid is
finite: there is no infinite chain of such rows starting at 2.

Source: https://oeis.org/A071066
Credit: @vincentmele
-/

namespace OMA.S_oeis_a071066

/-- `NextRow p q`: `q` is a valid row following `p` — a palindromic prime
with exactly six more digits than `p`, containing the digits of `p` as the
central block (three digits appended on each side). -/
def NextRow (p q : ℕ) : Prop :=
  p.Prime ∧ (Nat.digits 10 p).Palindrome ∧
    q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
    ∃ pre suf : List ℕ, pre.length = 3 ∧ suf.length = 3 ∧
      Nat.digits 10 q = pre ++ Nat.digits 10 p ++ suf

/-- The Honaker–Caldwell conjecture for A071066: every pyramid built from 2
by repeatedly building rows of six new digits is finite. -/
theorem main :
    ¬ ∃ f : ℕ → ℕ, f 0 = 2 ∧ ∀ n : ℕ, NextRow (f n) (f (n + 1)) := by
  sorry

end OMA.S_oeis_a071066
