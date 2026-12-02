import Mathlib

/-!
# A322004: Index i of the smallest Fibonacci number > n such that Fib(i) - n is a prime.

Source: https://oeis.org/A322004

`Nat.fib` is the Fibonacci sequence with `Nat.fib 0 = 0` and `Nat.fib 1 = Nat.fib 2 = 1`, the same
numbering the entry uses (`Fibonacci(3) = 2` in its examples). For `n >= 0` the entry looks at the
Fibonacci numbers larger than `n` in increasing order and records the index `i` of the first one
for which `Fib(i) - n` is prime; the value `0` would mean that no such index exists.

Encoding: `a n` is the least `i >= 1` with `n < Nat.fib i` and `(Nat.fib i - n).Prime`, and `0`
if there is no such index (`Nat.find` gives the least one, the `else` branch gives `0`). A prime
value of `Nat.fib i - n` is at least `2`, so `n < Nat.fib i` is implied by primality and the
definition matches the entry's search. Note that the entry's `0` cannot simply be avoided by
taking a larger `i`: `Nat.fib` grows without bound, so infinitely many candidates are tested.

`main` formalises the claim of the entry's comment: "The present sequence shows that any number
is the difference of a Fibonacci number and a prime", i.e. `a n != 0` for every `n`, i.e. for
every `n` some `Fib(i) - n` is prime. The entry asserts this without proof and supports it with
a b-file for `n = 0, ..., 5000` that contains no zero term; the values computed from the
definition above agree with all 5001 of them. The needed index is far from bounded by `n`
(`a(25) = 102`, and several `n < 5000` need an index above 7000), so the finitely many known
values say little about the general claim.
-/

namespace OMA.S_oeis_a322004

/-- A322004(n): the least index `i >= 1` such that `n < Nat.fib i` and `Nat.fib i - n` is prime,
or `0` if there is no such index. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 1 ≤ i ∧ n < Nat.fib i ∧ (Nat.fib i - n).Prime then Nat.find h else 0

theorem main : ∀ n : ℕ, a n ≠ 0 := by
  sorry

end OMA.S_oeis_a322004
