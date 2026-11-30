import Mathlib

/-!
# OEIS A242807: smallest lesser twin prime with twin-prime index n

Source: https://oeis.org/A242807

The OEIS entry reads (offset 1):

  Smallest lesser of twin primes (A001359) with index n,
  or a(n) = 0, if there are no such twin primes.

and the conjecture recorded in its COMMENTS section is

  We conjecture that, for every n, a(n) > 0.

The word "index" is not the position in A001359. It is defined through two
other OEIS entries, and the definitions below follow that chain literally.

1. `lpf(m)` is the least prime factor of `m` (Mathlib's `Nat.minFac`).

2. A242758 (offset 2) is the sequence

     Smallest even k such that lpf(k-1) > lpf(k-3) >= prime(n),

   where `prime(n)` is the n-th prime in the usual 1-indexed OEIS numbering.
   Its first terms are 6, 8, 14, 14, 20, 20, 32, 32, 32, 44, ...

3. A242767 explains how a twin-prime pair gets its index: if `{p, p+2}` is a
   pair of twin primes then `p+3 = (p+2)+1` occurs in A242758, and the
   multiplicity of `p+3` in A242758 is called the *index* of the pair.

4. A242807(n) is then the smallest lesser twin prime whose index is `n`, and
   0 when no lesser twin prime has index `n`.

So the conjecture says: every positive integer occurs as the index of some
twin-prime pair. Its first values are 3, 11, 29, 59, 137, 101, 2309, 1151, ...

The two definitions below reproduce those data exactly: A242758 begins
6, 8, 14, 14, 20, 20, 32, 32, 32, 44, 44, 44, 62 and the induced values of
A242807 begin 3, 11, 29, 59, 137, 101.

Everything is stated over `Nat`; `sInf` of the empty set is `0` in `Nat`, which
is exactly the "a(n) = 0 if there is no such twin prime" convention.
-/

namespace OMA.S_oeis_a242807

/-- OEIS A242758 (offset 2): the smallest even `k` such that
`lpf (k - 1) > lpf (k - 3) >= prime(n)`, where `prime(n)` is the `n`-th prime
in 1-indexed OEIS numbering, i.e. `Nat.nth Nat.Prime (n - 1)`.

`Nat.minFac` is the least prime factor. -/
noncomputable def A242758 (n : ℕ) : ℕ :=
  sInf {k : ℕ | Even k ∧ Nat.minFac (k - 1) > Nat.minFac (k - 3) ∧
    Nat.minFac (k - 3) ≥ Nat.nth Nat.Prime (n - 1)}

/-- The index of the twin-prime pair `{p, p+2}` (OEIS A242767): the number of
times `p + 3` occurs in A242758. A242758 has offset 2, so its indices start
at 2. -/
noncomputable def twinIndex (p : ℕ) : ℕ :=
  {n : ℕ | 2 ≤ n ∧ A242758 n = p + 3}.ncard

/-- OEIS A242807 (offset 1): the smallest lesser twin prime whose index is `n`,
or `0` if no lesser twin prime has index `n` (the empty `sInf` is `0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2) ∧ twinIndex p = n}

/-- Shevelev's conjecture (OEIS A242807): for every `n >= 1` there is a twin
prime pair of index `n`, i.e. `a(n) > 0`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a242807
