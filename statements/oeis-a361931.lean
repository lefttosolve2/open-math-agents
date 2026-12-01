import Mathlib

/-!
# A361931: a(n) is the smallest number k such that A361929(k) = prime(n), or -1 if no such prime exists.

Source: https://oeis.org/A361931
Credit: @GodGMN

A361929 (offset 1) is defined by `b(1) = 2` and, for `n > 1`, `b(n)` is the smallest positive
integer `> 1` not to share a factor with the terms `b(n-c), ..., b(n-1)`, where
`c = gcd(n-1, b(n-1))` (2, 3, 2, 3, 2, 3, 5, 2, 3, 7, ...). A361931(n) is the index of the first
occurrence of `prime(n)` in A361929, or `-1` if it does not occur. The entry states: "It is
conjectured that all primes appear in A361929", that is, no term of A361931 is `-1`. We state:
every prime `p` equals `b(k)` for some `k ≥ 1`.

Conventions (the definition of A361929 is the one used in `statements/oeis-a361929.lean`):
`terms k` lists `b(1), ..., b(k+1)`, newest first. The next term has index `n = k + 2`, so
`c = gcd(k + 1, b(k + 1))`, and `b(n-c), ..., b(n-1)` are the first `c` entries of the list
(`1 ≤ c ≤ k + 1`, so they all exist). Not sharing a factor means being coprime. The set under
`sInf` is nonempty (it contains every large prime). `b 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a361931

/-- The term following the earlier terms `l` (newest first), where `l` has `k + 1` entries. -/
noncomputable def next (k : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ ∀ i : ℕ, i < Nat.gcd (k + 1) (l.headD 0) → Nat.Coprime m (l.getD i 0)}

/-- The first `k + 1` terms of A361929, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next k (terms k) :: terms k

/-- A361929(n) for `n ≥ 1` (`b 0 = 0` is a placeholder outside the offset). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : ∀ p : ℕ, p.Prime → ∃ k : ℕ, 1 ≤ k ∧ b k = p := by
  sorry

end OMA.S_oeis_a361931
