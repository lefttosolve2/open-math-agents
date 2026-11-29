import Mathlib

/-!
# A364118: a(n) = 3*A364114(n) - 11*A364114(n-1).

Source: https://oeis.org/A364118
Credit: @trnorga

A364114 (offset 0) is defined in the entry by the Maple program

  A364114 := n -> coeff(series(1/(1-x)*LegendreP(n, (1+x)/(1-x))^3, x, 21), x, n),

that is, A364114(n) = [x^n] (1-x)^(-1) * P_n((1+x)/(1-x))^3, where P_n is the Legendre
polynomial; A364118 is a(n) = 3*A364114(n) - 11*A364114(n-1) for n >= 1 (offset 1).

The coefficient is computed as follows. P_n(t) = sum_j C(n,j) * C(n+j,j) * ((t-1)/2)^j, and
for t = (1+x)/(1-x) we have (t-1)/2 = x/(1-x); also [x^r] (1-x)^(-(s+1)) = C(r+s, s). Hence,
with only triples j1 + j2 + j3 <= n contributing,

  A364114(n) = sum over i, j, k <= n of
                 C(n,i)C(n+i,i) * C(n,j)C(n+j,j) * C(n,k)C(n+k,k) * C(n,i+j+k),

which is the finite sum defining A364114 below. Controls (computed out of band): the values at
n = 0..12 are 1, 7, 163, 5623, 235251, 11009257, 554159719, 29359663991, 1615702377331,
91558286583757, 5310712888211413, 313940484249068761, 18853030977961798359, matching the
b-file of A364114, and a(1..6) = 10, 412, 15076, 643900, 30440010, 1541377330, matching the
data line of A364118.

Conjecture of the entry (labelled 1 there; note a(1) = 10):

  the supercongruences a(p) == a(1) (mod p^5) hold for all primes p >= 7
  (checked in the entry up to p = 101).

Only this one claim is stated. Remarks of the same entry, not stated here: for r >= 2,
a(p^r) == a(p^(r-1)) (mod p^(3r+3)) for all primes p >= 7; and the rational sequence
b(n) = A364114(n)^21 / A364114(n-1)^11 is conjectured to satisfy both supercongruences.
-/

namespace OMA.S_oeis_a364118

/-- A364114(n) = [x^n] (1-x)^(-1) * P_n((1+x)/(1-x))^3, in the binomial form derived above. -/
def A364114 (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    (n.choose i : ℤ) * ((n + i).choose i : ℤ) * (n.choose j : ℤ) * ((n + j).choose j : ℤ) *
      (n.choose k : ℤ) * ((n + k).choose k : ℤ) * (n.choose (i + j + k) : ℤ)

/-- A364118: a(n) = 3*A364114(n) - 11*A364114(n-1), for n >= 1 (the OEIS offset). -/
def a (n : ℕ) : ℤ := 3 * A364114 n - 11 * A364114 (n - 1)

/-- Conjecture of A364118: a(p) is congruent to a(1) modulo p^5 for every prime p >= 7. -/
theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p → a p ≡ a 1 [ZMOD (p : ℤ) ^ 5] := by
  sorry

end OMA.S_oeis_a364118
