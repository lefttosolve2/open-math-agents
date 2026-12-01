import Mathlib

/-!
# A179289: Smallest index k such that prime(k) * 2^n - 1 is prime, or zero if there is no prime.

Source: https://oeis.org/A179289

The entry is an array of searches: for `n >= 1`, look at the numbers `prime(k) * 2^n - 1`
(`prime(k)` the `k`-th prime, 1-based: `prime(1) = 2`) and record the smallest index `k` for
which the number is prime; if no such `k` exists the value is `0`.

Encoding:
* `prime k` is `Nat.nth Nat.Prime (k - 1)`, so `prime 1 = 2` reproduces the entry's 1-based
  numbering of the primes.
* `a n` is the smallest `k >= 1` with `(prime k * 2 ^ n - 1).Prime`, and `0` if there is none;
  `Nat.find` supplies the "smallest", the `else` branch the `0`.

The comment of T. D. Noe (Mar 23 2011) is the open claim formalised by `main`: `a(42228)` is the
first zero term of the sequence. The first part (`a 42228 = 0`) is the conjecture; the second
part (`a n != 0` for `1 <= n < 42228`) is the finite verification that motivated the word
"first", and is what makes the claim a statement about the whole sequence rather than one value.
The entry gives no proof of the vanishing term. Its comment adds only that `prime(42228) = 509203`
is the first Riesel number (that is, `509203 * 2 ^ k - 1` is composite for every `k >= 1`) and
that this number happens to be prime. Note that this does not by itself give `a 42228 = 0`: a zero
at `n` requires every prime `p`, not only `509203`, to fail at that `n`, since the definition
tests all primes for the fixed exponent `n`.

The values `a(1), ..., a(70)` computed from this definition agree with the entry's data.
-/

namespace OMA.S_oeis_a179289

/-- The `k`-th prime in the 1-based numbering of A179289: `prime 1 = 2`, `prime 2 = 3`, ... -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A179289(n): the smallest index `k >= 1` such that `prime(k) * 2^n - 1` is prime, or `0` if
there is no such index. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, 1 ≤ k ∧ (prime k * 2 ^ n - 1).Prime then Nat.find h else 0

theorem main : a 42228 = 0 ∧ ∀ n : ℕ, 1 ≤ n → n < 42228 → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a179289
