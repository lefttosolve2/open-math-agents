import Mathlib

/-!
# A387201: numbers `k` such that `32 * 3^k + 1` is prime

Source: https://oeis.org/A387201
Credit: @thread3d

A387201 lists the `k` for which `32 * 3^k + 1` is prime: 1, 4, 8, 9, 32, 36, ... Its comment states
the conjecture that this sequence meets A387197 (the `k` for which `32 * 3^k - 1` is prime) at
`k = 4` alone, giving the twin primes `2591, 2593` with centre `N = 2^5 * 3^4 = 2592`. The rest of the
comment records why no other intersection can be *expected*: any such `k` must be even (for odd `k`
one of `N - 1`, `N + 1` is divisible by 5), a covering system removes every residue class except
`k ≡ 4 (mod 60)`, and for `k > 4` in that class the search to `10^5` found nothing.

`main` states the conjecture exactly: the two sequences meet at `k = 4` and nowhere else.

Conventions: `k` ranges over `ℕ` including `0`; `32 * 3^0 - 1 = 31` is prime (A387197 begins `0, 3, 4,
6, ...`), while `32 * 3^0 + 1 = 33` is not, so `k = 0` is correctly excluded by the left conjunct. The
subtraction in `Q` is exact because `32 * 3^k ≥ 32`.
-/

namespace OMA.S_oeis_a387201

/-- A387201: `k` such that `32 * 3^k + 1` is prime. -/
def P (k : ℕ) : Prop := Nat.Prime (32 * 3 ^ k + 1)

/-- A387197: `k` such that `32 * 3^k - 1` is prime. -/
def Q (k : ℕ) : Prop := Nat.Prime (32 * 3 ^ k - 1)

theorem main : ∀ k : ℕ, (P k ∧ Q k ↔ k = 4) := by
  sorry

end OMA.S_oeis_a387201
