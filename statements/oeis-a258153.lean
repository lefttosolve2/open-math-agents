import Mathlib

/-!
# A258153: Numbers of the form p^2 + q with p, q and 2*p + 3 all prime.

Source: https://oeis.org/A258153
Credit: @trnorga

The conjecture formalized here is the one stated in A258141 (Zhi-Wei Sun,
May 22 2015) and quoted verbatim in the Comments of A258153:

  Conjecture: For any integer n > 0, we have a(n+r) > 0 for some r = 0,1,2,3,4,5,

where `a(n)` is the number of ways to write `n` as `p^2 + q` with `p`, `q` and
`2*p + 3` all prime (A258141); `a(n) > 0` says exactly that `n` is a term of
A258153. Sun also records that this was verified for n up to 10^8, and that it
implies that there are infinitely many primes `p` with `2*p + 3` prime (a
remark, not part of the claim stated here).

`ways` below is that counting function: the candidate values of `p` range over
`0 .. n`, and `Nat.Prime 0` is false, so a `p` with `p ^ 2 > n` (where Lean's
truncated `n - p ^ 2` would be `0`) contributes nothing. Hence no spurious
representation is counted and `ways` agrees with A258141.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a258153

/-- `ways n` is the number of ways to write `n` as `p ^ 2 + q` with `p`, `q` and
`2 * p + 3` all prime. This is OEIS A258141. -/
def ways (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (2 * p + 3) ∧ Nat.Prime (n - p ^ 2))).card

/-- Any six consecutive positive integers contain at least one number of the form
`p ^ 2 + q` with `p`, `q` and `2 * p + 3` all prime, i.e. at least one term of
A258153 (conjecture of A258141). -/
theorem main : ∀ n : ℕ, 0 < n → ∃ r : ℕ, r ≤ 5 ∧ 0 < ways (n + r) := by
  sorry

end OMA.S_oeis_a258153
