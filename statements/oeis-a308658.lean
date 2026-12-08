import Mathlib

/-!
# A308658: Square array read by downward antidiagonals: A(n, k) is the number of primes between the n-th and (n+k)-th perfect powers with exponent > 1, k > 0.

Source: https://oeis.org/A308658
Credit: @moopmopper

Comment in the entry: The Redmond-Sun conjecture implies that A(n, 1) is 0 for only finitely
many values of n and A(n, k) > 0 for all n and k when k > 1.

Conventions:
* The perfect powers are A001597, `m = x^e` with `x ≥ 1` and `e ≥ 2`, which includes `1`:
  `1, 4, 8, 9, 16, 25, 27, 32, ...`. `pp n` is the `n`-th of them in increasing order (offset 1,
  so `pp 1 = 1`, `pp 2 = 4`, `pp 3 = 8`); `pp 0` is an unused junk value.
* As in the entry's formula, `A n k = π(pp (n + k)) - π(pp n)` with `π` = `Nat.primeCounting`
  (A000720), for `n ≥ 1`, `k ≥ 1`. Since perfect powers are not prime, this is the number of
  primes strictly between `pp n` and `pp (n + k)`.
* `main` states the two claims of the comment, which the Redmond-Sun conjecture implies (we do
  not assume or state the Redmond-Sun conjecture itself): only finitely many `n ≥ 1` have
  `A n 1 = 0`, and `A n k > 0` for all `n ≥ 1` and all `k ≥ 2`.
* Sanity check: with these definitions, rows `n = 1` and `n = 20` of the entry's example array
  (`k = 1..17`) are reproduced. Among the perfect powers up to `10^10`, `A n 1 = 0` exactly for
  `n = 3, 6, 8, 14, 60, 72, 216, 328, 361, 23268`, the gaps (8, 9), (25, 27), (32, 36),
  (121, 125), (2187, 2197), (3125, 3136), (32761, 32768), (79507, 79524), (97336, 97344),
  (503284356, 503284375); no two of these gaps are adjacent, so `A n k > 0` for `k ≥ 2` there.
-/

namespace OMA.S_oeis_a308658

/-- `m` is a perfect power (A001597): `m = x ^ e` with `x ≥ 1` and `e ≥ 2` (so `1` counts). -/
def IsPerfectPower (m : ℕ) : Prop := ∃ x e : ℕ, 1 ≤ x ∧ 2 ≤ e ∧ m = x ^ e

/-- `pp n` = A001597(n), the `n`-th perfect power (offset 1): `pp 1 = 1`, `pp 2 = 4`,
`pp 3 = 8`, `pp 4 = 9`, ... -/
noncomputable def pp (n : ℕ) : ℕ := Nat.nth IsPerfectPower (n - 1)

/-- `A n k` = A308658's `A(n, k) = π(pp(n + k)) - π(pp(n))`, the number of primes between the
`n`-th and `(n + k)`-th perfect powers. -/
noncomputable def A (n k : ℕ) : ℕ := Nat.primeCounting (pp (n + k)) - Nat.primeCounting (pp n)

/-- `A(n, 1) = 0` for only finitely many `n`, and `A(n, k) > 0` whenever `k ≥ 2`. -/
theorem main :
    {n : ℕ | 1 ≤ n ∧ A n 1 = 0}.Finite ∧ ∀ n k : ℕ, 1 ≤ n → 2 ≤ k → 0 < A n k := by
  sorry

end OMA.S_oeis_a308658
