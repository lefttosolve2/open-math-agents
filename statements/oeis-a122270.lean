import Mathlib

/-!
# OEIS A122270: prime powers in numerators of Bernoulli numbers at regular primes

Source: https://oeis.org/A122270 (OEIS Foundation, CC BY-SA 4.0). See also A090997 and A122271.

A122270 lists the numbers `m` such that the numerator of the Bernoulli number `B(m)` is divisible
by a cube: 250, 686, 750, 1250, 1372, ...

Conjecture (COMMENT section of the entry), stated here in its three parts, for all regular primes
`p > 3` and integers `k > 0`:
1. the numerator of `B(2 p^k)` is divisible by `p^k`;
2. `m = 2 p^k` is the smallest index such that the numerator of `B(m)` is divisible by `p^k`;
3. every `m` such that the numerator of `B(m)` is divisible by `p^k` has the form `m = 2 s p^k`
   for an integer `s > 0`.

Conventions.
* `B(m)` is Mathlib's `bernoulli m` (generating function `x/(e^x - 1)`), and its numerator is
  `Rat.num`, an integer.
* Parts 2 and 3 range over even `m > 0`. For odd `m ≥ 3` one has `B(m) = 0`, whose numerator `0`
  is divisible by every `p^k`, so the literal reading would already fail at `m = 3`; `B(0) = 1`
  and `B(1) = -1/2` have numerators `±1`. The entry concerns the nonzero values `B(m)`, and
  `B(m) ≠ 0` for every even `m > 0`.
* A prime `p` is regular when it is coprime to the class number of the `p`-th cyclotomic field,
  as in `RegularPrimes.IsRegularPrime` of google-deepmind/formal-conjectures.
* Checked numerically outside Lean: all three parts hold for `p = 5, 7, 11, 13` and every `k` with
  `2 p^k ≤ 200`, over the even `m ≤ 200`. For the irregular prime `37` the numerator of `B(32)` is
  already divisible by `37`, so the regularity hypothesis is needed.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_oeis_a122270

/-- `p` is a regular prime: a prime coprime to the class number of `ℚ(ζ_p)`. -/
noncomputable def IsRegularPrime (p : ℕ) : Prop :=
  p.Prime ∧ p.Coprime (NumberField.classNumber (CyclotomicField p ℚ))

/-- The three-part conjecture in A122270. -/
theorem main :
    ∀ p k : ℕ, IsRegularPrime p → 3 < p → 0 < k →
      ((p : ℤ) ^ k ∣ (bernoulli (2 * p ^ k)).num) ∧
      (∀ m : ℕ, 0 < m → Even m → (p : ℤ) ^ k ∣ (bernoulli m).num → 2 * p ^ k ≤ m) ∧
      (∀ m : ℕ, 0 < m → Even m → (p : ℤ) ^ k ∣ (bernoulli m).num →
        ∃ s : ℕ, 0 < s ∧ m = 2 * s * p ^ k) := by
  sorry

end OMA.S_oeis_a122270
