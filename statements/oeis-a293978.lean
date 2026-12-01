import Mathlib

/-!
# A293978: the PrimeLatz conjecture — every orbit of the A174221 map is eventually periodic

Source: https://oeis.org/A293978
Credit: @Maticfu

The entry lists the orbit of `443` under the map of A174221,

  `a(n) = n/2` if `n` is even, and `a(n) = n + p + q + r` if `n` is odd, where `p < q < r` are the
  three smallest primes greater than `n`,

and records Angelini's PrimeLatz conjecture: *the orbit under A174221 becomes periodic for any
initial value*. Computations up to `10^8` find only one nontrivial loop besides the fixed point `0`.

`main` is that conjecture: for every `n`, some iterate of `n` repeats an earlier one (a finite orbit
that repeats is eventually periodic). A293978 itself is the orbit of `443`, A293980 the number of
steps to reach the loop. The definition of `f` below was checked against the data of A174221:
`f 0, f 1, ..., f 11 = 0, 11, 1, 26, 2, 36, 3, 48, 4, 50, 5, 60`.
-/

namespace OMA.S_oeis_a293978

/-- `nextThreePrimes n`: the sum of the three smallest primes greater than `n`. -/
noncomputable def nextThreePrimes (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 3, Nat.nth Nat.Prime (Nat.count Nat.Prime (n + 1) + k)

/-- The map of A174221: halve an even number, add the next three primes to an odd one. -/
noncomputable def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n + nextThreePrimes n

/-- Angelini's PrimeLatz conjecture: every orbit of `f` is eventually periodic. -/
theorem main : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ (f^[i]) n = (f^[j]) n := by
  sorry

end OMA.S_oeis_a293978
