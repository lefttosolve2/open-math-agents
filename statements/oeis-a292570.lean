import Mathlib
/-!
# OEIS A292570: least k with A171102(n) + A171102(k) pandigital

Source: https://oeis.org/A292570

`a(n)` is the least `k > 0` such that `A171102(n) + A171102(k)` is again a term of
A171102, the pandigital numbers (numbers containing each digit `0, ..., 9` at least once).

The entry comments that `a(n)` is always well defined: for `N = A171102(n)` pandigital,
the number `M(N) = 123456789 * 10^k` with `k = # digits of N` is pandigital, and so is
`N + M(N)`. We formalize exactly this well-definedness statement: `a(n) > 0` means the
set `{k > 0 | A171102(n) + A171102(k) pandigital}` is nonempty, since `sInf` of an empty
set is `0`. (The stronger conjecture that a 10-digit solution always exists is *not*
formalized here.)

Conventions:
* `Pandigital N` means every `d < 10` occurs in `Nat.digits 10 N`.
* `pan n = Nat.nth Pandigital (n - 1)` is A171102(n), 1-indexed (offset 1);
  `Nat.nth` is 0-indexed, hence the shift.
* `a n = sInf {k | 0 < k ∧ Pandigital (pan n + pan k)}`.
-/
namespace OMA.S_oeis_a292570

/-- The pandigital numbers (A171102): every digit `0`-`9` occurs at least once. -/
def Pandigital (N : ℕ) : Prop := ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 N

instance : DecidablePred Pandigital := by
  intro N
  unfold Pandigital
  infer_instance

/-- A171102(n), 1-indexed (via `Nat.nth`, which is 0-indexed). -/
noncomputable def pan (n : ℕ) : ℕ := Nat.nth Pandigital (n - 1)

/-- A292570(n): the least `k > 0` with `pan n + pan k` pandigital
(`sInf`, equal to `0` exactly when the set is empty). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Pandigital (pan n + pan k)}

/-- `a(n)` is well defined for every `n`: the defining set is nonempty. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a292570
