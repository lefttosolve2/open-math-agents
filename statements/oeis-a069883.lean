import Mathlib

/-!
# OEIS A069883: smallest nontrivial palindromic n-th perfect power

Source: https://oeis.org/A069883
Credit: @max-otc

Claim: the sequence a is bounded, where a(n) is the smallest palindromic n-th perfect power
(a(1) = 1, and a(n) > 1 for n > 1). Offset 1, so n ranges over n ≥ 1.
Convention: palindromic means the base-10 digit list equals its reverse. The statement also
asserts that for n ≥ 2 the defining set is nonempty, so that sInf cannot give a spurious 0.
-/

namespace OMA.S_oeis_a069883

/-- m is a palindrome greater than 1 and is a perfect n-th power. -/
def P (n m : ℕ) : Prop :=
  1 < m ∧ Nat.digits 10 m = (Nat.digits 10 m).reverse ∧ ∃ k : ℕ, k ^ n = m

/-- A069883: a(1) = 1, and for n ≥ 2 the least palindromic n-th power greater than 1. -/
noncomputable def a (n : ℕ) : ℕ := if n = 1 then 1 else sInf {m | P n m}

theorem main : ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → a n ≤ B ∧ (2 ≤ n → ∃ m, P n m) := by
  sorry

end OMA.S_oeis_a069883
