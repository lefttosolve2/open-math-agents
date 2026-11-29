import Mathlib

/-!
# A Fibonacci-congruence sequence and its primality conjecture

Source: https://oeis.org/A214785
Credit: @stoyanov-x

OEIS A214783 gives the least `k` such that `n` divides `F(k) + 3`, where
`F(0) = 0`. OEIS A214785 lists the `n` for which that least index equals
`n + 6`; the source conjectures that all its terms are prime.
-/

namespace OMA.S_oeis_a214785

/-- OEIS A214783: the least Fibonacci index `k` with
`n ∣ F(k) + 3`. -/
noncomputable def leastFibonacciIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | n ∣ Nat.fib k + 3}

/-- The defining predicate of OEIS A214785. -/
def isTerm (n : ℕ) : Prop :=
  leastFibonacciIndex n = n + 6

/-- **OEIS A214785 conjecture.** Every term is prime. -/
theorem main : ∀ n : ℕ, isTerm n → n.Prime := by
  sorry

end OMA.S_oeis_a214785
