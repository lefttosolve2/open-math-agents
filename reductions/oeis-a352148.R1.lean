import OMAStatements.S_oeis_a352148
import Mathlib

/-!
# A352148: reduction of the conjecture `a(n) = 10^(n-13)` for `n >= 17`

The conjecture says that, from `n = 17` on, the `n`-th integer `m` whose triangular
number `m*(m+1)/2` has all of its nonzero decimal digits equal is `10^(n-13)`, i.e.
`10000, 100000, ...`.

The key observation is that `10^k` always qualifies: for `k >= 1`,
`T(10^k) = 10^k*(10^k+1)/2 = 5*10^(2k-1) + 5*10^(k-1)`, whose decimal expansion is
`5`, then zeros, then `5`, then zeros. So the conjecture splits cleanly into

* `H1` (the easy, unconditional half): `P (10^k)` holds for every `k >= 4`;
* `H2` (the arithmetic core): exactly `k + 12` members of the list lie below `10^k` for
  every `k >= 4`, i.e. `Nat.count P (10^k) = k + 12`.

Together they force `Nat.nth P (n-1) = 10^(n-13)`: with `k = n - 13` the counter
`H2` gives `Nat.count P (10^k) = n - 1`, and `Nat.nth_count` applied to `H1` turns the
`(n-1)`-th member into `10^k` itself.
-/

namespace OMA.R_oeis_a352148_R1

open OMA.S_oeis_a352148

/-- The easy half: `10^k` itself is a member of the list, for every `k >= 4`
(its triangular number `5*10^(2k-1) + 5*10^(k-1)` only has the nonzero digit `5`). -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → P (10 ^ k)

/-- The arithmetic core: below `10^k` there are exactly `k + 12` members of the list.
For `k = 4` these are the sixteen values
`0, 1, 2, 3, 4, 10, 11, 24, 36, 44, 77, 100, 141, 363, 1000, 1095`, and each further
power of ten below `10^k` contributes exactly one more member. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → @Nat.count P (Classical.decPred P) (10 ^ k) = k + 12

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352148.main := by
  intro h1 h2 n hn
  have hk : 4 ≤ n - 13 := by omega
  have hc : @Nat.count P (Classical.decPred P) (10 ^ (n - 13)) = n - 1 := by
    rw [h2 (n - 13) hk]
    omega
  rw [← hc]
  exact @Nat.nth_count P (Classical.decPred P) (10 ^ (n - 13)) (h1 (n - 13) hk)

end OMA.R_oeis_a352148_R1
