import Mathlib

/-!
# Coefficients for Expansions of $1-\zeta_p$

Source: https://mathoverflow.net/questions/404727
Credit: @pankajarm

What is stated: for a prime p, a field K of characteristic zero and a primitive p-th root of unity
ζ in K, write (1 - ζ)^n = ∑_{i=0}^{p-2} c_{i,n} ζ^i with integers c_{i,n}. Then such integers exist,
are unique, and are given by the closed form
  c_{i,n} = A(p,n,i) - A(p,n,p-1),   A(p,n,r) = ∑_{0 ≤ j ≤ n, j ≡ r mod p} (-1)^j * binomial(n,j).
The first conjunct of `main` says the closed form does expand (1 - ζ)^n; the second says any integer
coefficients doing so agree with the closed form for all 0 ≤ i ≤ p - 2.
Reading choices: K is any field of characteristic zero containing a primitive p-th root of unity
(this covers both the p-adic field Q_p(ζ_p) and the complex numbers named by the asker); n ranges
over all natural numbers including 0; closed form is read as an explicit finite sum of signed
binomial coefficients over a residue class modulo p, in terms of p, n and i only.
Asks left out: whether a closed form free of any summation exists, and the observed periodicity
modulo p(p-1).
How it is settled: proved in the proof file (binomial theorem, reduction of exponents modulo p,
the relation 1 + ζ + ... + ζ^(p-1) = 0, and uniqueness from the degree of the minimal polynomial).
-/

namespace OMA.S_mo_404727

/-- The alternating binomial sum over the residue class `r` modulo `p`:
`A p n r = ∑_{0 ≤ j ≤ n, j % p = r} (-1)^j * binomial(n, j)`. -/
def A (p n r : ℕ) : ℤ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % p = r), (-1 : ℤ) ^ j * (n.choose j : ℤ)

theorem main : ∀ (p : ℕ), p.Prime → ∀ (K : Type*) [Field K] [CharZero K] (ζ : K),
    IsPrimitiveRoot ζ p → ∀ (n : ℕ),
      (1 - ζ) ^ n = ∑ i ∈ Finset.range (p - 1), ((A p n i - A p n (p - 1) : ℤ) : K) * ζ ^ i ∧
      ∀ (c : ℕ → ℤ), (1 - ζ) ^ n = ∑ i ∈ Finset.range (p - 1), (c i : K) * ζ ^ i →
        ∀ i < p - 1, c i = A p n i - A p n (p - 1) := by sorry

end OMA.S_mo_404727
