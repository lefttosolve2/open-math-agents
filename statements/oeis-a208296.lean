import Mathlib

/-!
# OEIS A208296: Smallest positive nontrivial odd solution of x^2 ≡ 1 (mod 3 * prime(n + 2))

Source: https://oeis.org/A208296

For `n ≥ 1`, let `p = prime(n + 2) = A000040(n + 2)` (`p ≥ 5`), so `A001748(n + 2) = 3 * p`.
The trivial solutions of `x^2 ≡ 1 (mod 3 * p)` have positive representatives `1` and `3 * p - 1`,
and `a(n)` is the smallest positive nontrivial odd solution (`11, 13, 23, 25, 35, 37, ...`).

Using `0`-indexed `Nat.nth Nat.Prime` (`Nat.nth Nat.Prime 0 = 2`, `1 ↦ 3`, `2 ↦ 5`), OEIS
`prime(n + 2)` equals `Nat.nth Nat.Prime (n + 1)`. We state the explicit formula in terms of
`p mod 6`, Wolfdieter Lang's triangular-number formula `a(n)^2 = 8 * T(K(n)) + 1 = 24 * p * A024699(n) + 1`,
the parity of `⌊a(n)^2 / (3 * p)⌋ = 8 * A024699(n)`, and the induced congruence
`a(n)^2 ≡ 1 (Modd 3 * p)` (see OEIS A203571 and A024699).
-/

namespace OMA.S_oeis_a208296

/-- `A001748(n + 2) = 3 * prime(n + 2)` using `0`-indexed `Nat.nth Nat.Prime`. -/
noncomputable def modVal (n : ℕ) : ℕ :=
  3 * Nat.nth Nat.Prime (n + 1)

/-- `a(n)`: smallest positive nontrivial odd solution of `x ^ 2 ≡ 1 [MOD 3 * prime(n + 2)]`. -/
noncomputable def a (n : ℕ) : ℕ :=
  let m := modVal n
  sInf {x : ℕ | 0 < x ∧ Odd x ∧ x ^ 2 ≡ 1 [MOD m] ∧ ¬ (x ≡ 1 [MOD m]) ∧ ¬ (x ≡ m - 1 [MOD m])}

/-- `Modd m x` (OEIS A203571): `x % m` if `⌊x / m⌋` is even, and `(-x) % m` if `⌊x / m⌋` is odd. -/
def modd (m x : ℕ) : ℕ :=
  if Even (x / m) then x % m else (m - x % m) % m

/-- Explicit formula, triangular/A024699 identity, quotient parity, and `Modd` congruence for A208296. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    let p := Nat.nth Nat.Prime (n + 1)
    let k := if p % 6 = 1 then p - 1 else p
    a n = (if p % 6 = 1 then 2 * p - 1 else 2 * p + 1) ∧
    (a n) ^ 2 = 8 * (k * (k + 1) / 2) + 1 ∧
    (a n) ^ 2 = 24 * p * ((p + 3) / 6) + 1 ∧
    Even ((a n) ^ 2 / (3 * p)) ∧
    (a n) ^ 2 / (3 * p) = 8 * ((p + 3) / 6) ∧
    modd (3 * p) ((a n) ^ 2) = 1 := by
  sorry

end OMA.S_oeis_a208296
