import Mathlib

/-!
# A308658: Square array read by downward antidiagonals: A(n, k) is the number of primes between the n-th and (n+k)-th perfect powers with exponent > 1, k > 0

Source: https://oeis.org/A308658
Credit: @bufoproover

For positive indices n and k, A(n, k) counts the primes strictly between the
n-th and (n+k)-th perfect powers. The perfect powers are the distinct values
b^e with positive natural base b and natural exponent e > 1, listed in
increasing order starting at index 1 with the value 1. The downward
antidiagonals specify how the array is read, not a restriction on its entries. ([oeis.org](https://oeis.org/A308658))

The Redmond-Sun conjecture is taken in its ten-exception form: for two
increasing perfect-power values whose bases and exponents all exceed 1, the
open interval is prime-free exactly when its ordered pair of endpoints is one
of the ten pairs listed below. ([planetmath.org](https://planetmath.org/redmondsunconjecture))

The Redmond-Sun conjecture implies that A(n, 1) is 0 for only finitely many
values of n and A(n, k) > 0 for all n and k when k > 1.
-/

namespace OMA.S_oeis_a308658

def IsPerfectPower (m : ℕ) : Prop :=
  ∃ b e : ℕ, 0 < b ∧ 1 < e ∧ m = b ^ e

noncomputable def perfectPower (n : ℕ) : ℕ :=
  Nat.nth IsPerfectPower (n - 1)

noncomputable def A (n k : ℕ) : ℕ :=
  ((Finset.Ioo (perfectPower n) (perfectPower (n + k))).filter Nat.Prime).card

def redmondSunExceptions : Finset (ℕ × ℕ) :=
  { (2 ^ 3, 3 ^ 2), (5 ^ 2, 3 ^ 3), (2 ^ 5, 6 ^ 2), (11 ^ 2, 5 ^ 3),
    (3 ^ 7, 13 ^ 3), (5 ^ 5, 56 ^ 2), (181 ^ 2, 2 ^ 15), (43 ^ 3, 282 ^ 2),
    (46 ^ 3, 312 ^ 2), (22434 ^ 2, 55 ^ 5) }

def RedmondSun : Prop :=
  ∀ x y a b : ℕ, 1 < x → 1 < y → 1 < a → 1 < b → x ^ a < y ^ b →
    ((x ^ a, y ^ b) ∈ redmondSunExceptions ↔
      ¬ (∃ p : ℕ, Nat.Prime p ∧ x ^ a < p ∧ p < y ^ b))

theorem main : RedmondSun →
    Set.Finite {n : ℕ | 0 < n ∧ A n 1 = 0} ∧
      (∀ n k : ℕ, 0 < n → 1 < k → 0 < A n k) := by
  sorry

end OMA.S_oeis_a308658
