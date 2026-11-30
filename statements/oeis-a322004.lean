import Mathlib

/-!
# A322004: Index i of the smallest Fibonacci number > n such that Fib(i) - n is a prime

Source: https://oeis.org/A322004
Credit: @eltociear

The entry defines `a(n)` as the index of the smallest Fibonacci number larger than `n`
for which `Fib(i) - n` is prime, "or 0 if no such index exists", and its comment says:
"The present sequence shows that any number is the difference of a Fibonacci number and a
prime, or such that n + some prime = some Fibonacci number." `main` states that: for
every `n` there is an index `i` with `Fib(i) - n` prime.

Checked numerically: for every `n < 1000` some `i <= 3591` works (n = 25 needs i = 102,
matching the entry's remark; n = 857 needs i = 3591).
-/

namespace OMA.S_oeis_a322004

theorem main : ∀ n : ℕ, ∃ i : ℕ, (Nat.fib i - n).Prime := by
  sorry

end OMA.S_oeis_a322004
