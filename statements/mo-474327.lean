import Mathlib

/-!
# Formula for π involving exponents of Mersenne primes

Source: https://mathoverflow.net/questions/474327
Credit: @lightsmite

Claim asked about by Pedja (MathOverflow, 2 July 2024):
$$\pi=\frac{S_0S_2}{M_3M_5}\cdot\Bigl(\prod_{p\equiv 1 \pmod 4}\frac{p}{p-1}\Bigr)\cdot
  \Bigl(\prod_{p\equiv 3 \pmod 4}\frac{p}{p+1}\Bigr),$$
where `M_3 = 2^3 - 1`, `M_5 = 2^5 - 1`, `p` runs over the exponents of Mersenne primes, and
`S_i = S_{i-1}^2 - 2` with `S_0 = 4` (so `S_2 = 194`). The poster evaluates the product over the
first 50 odd exponents of Mersenne primes and compares it with π.

Formalization notes:
* `S_i` is Mathlib's Lucas–Lehmer sequence `LucasLehmer.s` (`s 0 = 4`, `s (i+1) = s i ^ 2 - 2`) and
  `M_q` is Mathlib's `mersenne q = 2 ^ q - 1`, so the constant factor is `4 * 194 / (7 * 31)`.
* `p` runs over the odd `p` with `2 ^ p - 1` prime (the source's "odd exponents of Mersenne primes";
  the exponent `2` fits neither congruence class). Every such `p` is ≡ 1 or 3 mod 4, so `factor p`
  is `p / (p - 1)` or `p / (p + 1)` accordingly; the subtraction is in `ℝ`.
* The infinite product is read, as in the poster's computation, as the limit of the partial
  products over the exponents in increasing order: `partialProd N` uses the exponents `p ≤ N`. If there
  are only finitely many Mersenne primes this is the finite product (and the claim would fail, as
  π is irrational).
* Numerical check: the partial products over the first 1, 2, 10 and 50 odd exponents differ from π
  by 0.45957, 0.21094, 0.023990 and 2.0017e-9, matching the table in the question.
-/

namespace OMA.S_mo_474327

open Filter Topology

/-- The factor contributed by an odd Mersenne prime exponent `p`:
`p / (p - 1)` if `p ≡ 1 (mod 4)` and `p / (p + 1)` if `p ≡ 3 (mod 4)`. -/
noncomputable def factor (p : ℕ) : ℝ :=
  if p % 4 = 1 then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) / ((p : ℝ) + 1)

/-- The odd exponents `p ≤ N` of Mersenne primes. -/
noncomputable def exponents (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => Odd p ∧ (mersenne p).Prime)

/-- `S_0 S_2 / (M_3 M_5)` times the product of `factor p` over the odd Mersenne exponents `p ≤ N`. -/
noncomputable def partialProd (N : ℕ) : ℝ :=
  ((LucasLehmer.s 0 * LucasLehmer.s 2 : ℤ) : ℝ) / ((mersenne 3 * mersenne 5 : ℕ) : ℝ) *
    ∏ p ∈ exponents N, factor p

theorem main : Tendsto partialProd atTop (𝓝 Real.pi) := by
  sorry

end OMA.S_mo_474327
